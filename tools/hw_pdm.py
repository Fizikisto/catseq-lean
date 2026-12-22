"""Chassis 2 only. RWG 2 IO0 on CH1, RF0 on CH2. Default to offline validation."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess

import numpy as np

import hw_scope_calib as scope
from hw_bus_probe import Bus, C_RWG, CHASSIS_MAC, HOST_MAC, store, validate_identity
from scan_test import PROBE_IMAGES

ROOT = Path(__file__).resolve().parents[1]
BASE_DLY = 0x000B7D5C
TAPS = (11, 10, 12)
OFF, ON = 0x1111, 0x1110
MARK = 603  # IO0 rising issue in the golden hw-scope-phase-pdm 0 prefix
TEMPLATE = ("hw-scope-phase-pdm", 0)
DIGITAL = ("hw-scope-digital", 64)  # IO0, nonce 1
CLEAN = ("hw-scope-clean", 0)
MUTE = ("hw-rwg-mute", 0)
INIT = ("hw-scope-init", 0)


def digest(words):
    return sha256(b"".join(w.to_bytes(4, "big") for w in words)).hexdigest()


def fixtures():
    programs = scope.images([MUTE, CLEAN, DIGITAL, INIT, TEMPLATE], scope.DEFAULT_EXE)
    golden = {(name, arg): sha for name, arg, _, sha in PROBE_IMAGES}
    golden[DIGITAL] = "7c737d12e52489f89ea4d0e1602426911fadec4d4b1422fa591d70951e2248ab"
    for key, words in programs.items():
        if digest(words) != golden[key]:
            raise ValueError(f"fixture changed: {key}")
    scope.validate_edge_images(programs)
    return programs


def check_segment(segment):
    """Allow only the RF0 gate and bounded waits. Compare against Lean fetch cycles."""
    n, gap = segment["width"], segment["gap"]
    words = segment["words"]
    if not (1 <= n <= 100 and 0 <= gap <= 110 and words[:4] == [
            0x02D30104, 0x00D00000, 0x22800000, 0x22901110]):
        raise ValueError("unexpected timer or PDM prologue")
    writes = [[3, ON]]
    tick = 4
    rest = iter(words[4:])
    for word in rest:
        if word in (0x22901110, 0x22901111):
            writes.append([tick, word & 0xFFFF])
            tick += 1
        elif word in (0x00D00000, 0x00F00000):
            tick += 1 if word == 0x00D00000 else 7
        elif word == 0x0F800000:  # CHI TIM 0, CLO TIM (d-1), AMK H RSM $01 4
            low = next(rest, 0)
            if not 0x0F90000A <= low <= 0x0F90006C or next(rest, None) != 0x02E30104:
                raise ValueError("invalid paired TIM wait")
            tick += 1 + (low & 0xFFFF)
        else:
            raise ValueError(f"unexpected gate instruction {word:#x}")
    expected = [[3, ON], [3+n, OFF]]
    if gap:
        expected.extend([[3+n+gap, ON], [3+2*n+gap, OFF]])
    if segment["repeat"]:
        expected.insert(1, [35, ON])
    if (writes != expected or writes != segment["writes"] or tick != segment["duration"]
            or tick > 199 or words[-1] != 0x22901111):
        raise ValueError("gate differs from request or replay")


def embed(template, segment, shift, strobe=False):
    # Keep the golden RF preparation through IO0 rise. Use the same mark clear
    # and cleanup tail after a 200-cycle marker. Never splice inside a gate.
    code = segment["words"].copy()
    if strobe:
        code[1] = template[16]  # unchanged RF0 PAR_UPD two slots before PDM
    pauses, singles = divmod(199 - segment["duration"], 7)
    words = (template[:106] + [0x00D00000] * shift + code + [0x00F00000] * pauses
             + [0x00D00000] * singles + [template[151]] + template[153:])
    if len(words) > 131072:
        raise ValueError("embedded PDM image exceeds ICH")
    issues = [[MARK + 1 + shift + t, v] for t, v in segment["writes"]]
    # Last mark falls at MARK+200+shift. 24 NOP P precede the cleanup write.
    trace = [[0, OFF], *issues, [MARK + 369 + shift, OFF]]
    if [w & 0xFFFF for w in words if w >> 20 == 0x229] != [v for _, v in trace]:
        raise ValueError("unexpected PDM write in assembled image")
    return dict(words=words, sha256=digest(words), pdm=trace, marker=MARK,
                width=segment["width"], gap=segment["gap"], shift=shift, strobe=strobe)


def windows(template, suite):
    result = subprocess.run(["lake", "env", "lean", "--run", "tools/PdmWindows.lean"],
                            cwd=ROOT, capture_output=True, text=True, check=True)
    cases = {}
    for line in result.stdout.splitlines():
        segment = json.loads(line)
        check_segment(segment)
        n, g = segment["width"], segment["gap"]
        if suite == "taps":
            if n+g not in (105, 110):
                continue
            for shift in (0, 1):
                cases[f"w{n}-p{n+g}-s{shift}"] = embed(template, segment, shift)
        elif g <= 12:
            mode = "repeat" if segment["repeat"] else "gap" if g else "width"
            if suite == "paired":
                if mode == "repeat" or (g or n) not in ([1, 2, 4, 6] if g else [1, 2, 4, 6, 63, 64, 65]):
                    continue
                cases[f"{mode}late-{g or n}"] = embed(template, segment, 1)
                if not g and n == 64:
                    cases["strobe-64"] = embed(template, segment, 0, True)
            cases[f"{mode}-{g or n}"] = embed(template, segment, 0)
    if len(cases) != {"gates": 36, "paired": 23, "taps": 24}[suite]:
        raise ValueError("incomplete scan")
    return cases


def delay(tap):
    # RWG &23 CDS, &10 DLY[19:16]. Preserve all other fields.
    value = (BASE_DLY & ~0xF0000) | (tap << 16)
    words = store(C_RWG, "cds.dly", value)
    if tap not in TAPS or words != [0x23880010, 0x23800000, 0x23900000 | value]:
        raise ValueError("unexpected delay command")
    return dict(value=value, words=words)


def plan(programs, suite, repeats):
    cases = windows(programs[TEMPLATE], suite)
    groups = []
    rng = random.Random(19)
    for rep in range(repeats):
        # Alternate sweep direction, with a reference measurement every round.
        taps = (TAPS if rep % 2 == 0 else TAPS[::-1]) if suite == "taps" else (11,)
        for tap in taps:
            order = list(cases)
            rng.shuffle(order)
            groups.append(dict(tap=tap, rep=rep, order=order))
    return dict(cases=cases, groups=groups, delays={str(t): delay(t) for t in TAPS},
                fixtures={str(k): digest(v) for k, v in programs.items()})


def check_delay(bus, expected):
    value, = bus.read(("cds.dly",), rwg=True)
    if value != expected:
        raise RuntimeError(f"CDS.DLY {value:#x}, expected {expected:#x}")
    return value


def cleanup(bus, programs):
    bus.write(programs[CLEAN], rwg=True)
    scope.calibration_muted(bus)


def collect(bus, instrument, programs, config, out):
    scope.arm(instrument, 1)
    scope.run_shot(bus, programs[DIGITAL], 0x59101)
    if not scope.captured(instrument, 1):
        raise RuntimeError("IO0 did not trigger CH1")
    t, v = scope.waveform(instrument, 1)
    _, height = scope.digital_edge(t, v)
    np.savez_compressed(out / "io0.npz", t=t, gpio=v)
    print(f"IO0: {height:.3f} V", flush=True)
    scope.run_shot(bus, programs[INIT], 0x59000)
    scope.calibration_muted(bus)
    check_delay(bus, BASE_DLY)
    with (out / "records.jsonl").open("x") as records:
        for group in config["groups"]:
            tap, rep = group["tap"], group["rep"]
            target = config["delays"][str(tap)]
            cleanup(bus, programs)
            check_delay(bus, BASE_DLY)
            try:
                if target["value"] != BASE_DLY:
                    bus.write(target["words"], rwg=True)
                check_delay(bus, target["value"])
                for name in group["order"]:
                    image = config["cases"][name]
                    t, gpio, rf = scope.rf_capture(instrument, bus, image["words"], 1, 2,
                                                  edge_mode="phase-pdm")
                    file = f"{name}-t{tap}-r{rep}.npz"
                    np.savez_compressed(out / file, t=t, gpio=gpio, rf=rf)
                    marker, _ = scope.digital_edge(t, gpio)
                    row = dict(file=file, name=name, rep=rep, marker=marker,
                               cds_dly=check_delay(bus, target["value"]), sha256=image["sha256"])
                    print(json.dumps(row), file=records, flush=True)
            finally:
                try:
                    cleanup(bus, programs)
                finally:
                    if target["value"] != BASE_DLY:
                        bus.write(config["delays"]["11"]["words"], rwg=True)
                    check_delay(bus, BASE_DLY)
            print(f"round {rep}, tap {tap}: {len(group['order'])} captures, restored", flush=True)


def live(programs, config, out):
    from oasm.rtmq2.intf import eth_intf

    if CHASSIS_MAC != "configure-local-chassis-mac":
        raise RuntimeError("expected Chassis 2")
    intf = eth_intf("eno1", dst=CHASSIS_MAC)
    if intf.src.hex(":") != HOST_MAC:
        raise RuntimeError("unexpected host")
    with scope.Vxi11(scope.SCOPE_IP) as instrument, intf:
        channels = scope.inspect(instrument)["channels"]
        if ([i for i, c in channels.items() if c["display"] == "1"] != [1, 2]
                or channels[1]["impedance"] != "OMEG" or channels[2]["impedance"] != "FIFT"):
            raise RuntimeError("expected IO0 on CH1 (1 MΩ) and RF0 on CH2 (50 Ω)")
        scope.configure(instrument, [1])
        scope.set_rf_input(instrument, 1, 2)
        bus = Bus(intf, 0, 3, 0.5)
        validate_identity(bus, 2, programs[MUTE])
        try:
            cleanup(bus, programs)
            check_delay(bus, BASE_DLY)
            collect(bus, instrument, programs, config, out)
        finally:
            try:
                cleanup(bus, programs)
                dly = check_delay(bus, BASE_DLY)
                pdm, dds, ap0 = bus.read(("pdm", "dds", "ap0"), rwg=True)
                result = dict(cds_dly=hex(dly), pdm=hex(pdm), dds=hex(dds), ap0=hex(ap0))
                (out / "shutdown.json").write_text(json.dumps(result) + "\n")
                print(result, flush=True)
            finally:
                instrument.write(":STOP")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true")
    mode.add_argument("--live", action="store_true")
    parser.add_argument("--confirm-io0-rf0", action="store_true")
    parser.add_argument("--suite", choices=("taps", "gates", "paired"), default="taps")
    parser.add_argument("--repeats", type=int, choices=range(1, 11), default=6)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    programs = fixtures()
    config = plan(programs, args.suite, args.repeats)
    path = args.output / "plan.json"
    if not args.live:
        args.output.mkdir(parents=True, exist_ok=False)
        path.write_text(json.dumps(config, indent=2) + "\n")
        print(len(config["cases"]), "images,", len(config["groups"]), "groups validated offline")
        return
    if not args.confirm_io0_rf0 or json.loads(path.read_text()) != config:
        parser.error("confirm the wiring and dry-run this exact configuration first")
    run = args.output / "capture"
    run.mkdir()
    live(programs, config, run)


if __name__ == "__main__":
    main()
