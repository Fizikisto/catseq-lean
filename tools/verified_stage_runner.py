#!/usr/bin/env python3
"""Run the RB1 mot_on control-flow shadow on test chassis 2."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import secrets
import statistics
import time

from hw_bus_probe import (
    Bus, CHASSIS_MAC, C_MAIN, C_RWG, DEFAULT_EXE, EPOCH_BASE, HOST_MAC, INTERFACE,
    START, check_muted, checked_words, download, isolated_broadcast, transmissions, validate_identity,
)
from scan import scan

NOMINAL = 1_250_250
UV_CYCLES = 2500
TAIL_CYCLES = 8
STAMP_CYCLES = 9
REMOTE = 3


@dataclass(frozen=True)
class StagePoint:
    settle: int
    nonce: int
    master: list[int]
    rwg: list[int]

    @property
    def duration(self):
        return self.settle + UV_CYCLES + TAIL_CYCLES


def compile_scan(settles, compiler, start_nonce):
    points = [(settle, (start_nonce + i) % 1024) for i, settle in enumerate(settles)]
    requests = [(f"hw-mot-{board}", settle * 1024 + nonce)
                for settle, nonce in points for board in ("master", "rwg")]
    responses = scan(requests, compiler)
    images = [checked_words(request, response) for request, response in zip(requests, responses, strict=True)]
    return [StagePoint(settle, nonce, images[2 * i], images[2 * i + 1])
            for i, (settle, nonce) in enumerate(points)]


class VerifiedStageRunner:
    """Dispatch a compiled two-board control-flow point on an initialized Bus."""

    def __init__(self, bus):
        self.bus = bus

    def check_rf_preload(self, words):
        self.bus.load(words, rwg=True)
        self.bus.write([START], rwg=True)
        time.sleep(0.003)
        exc, _, tone_words = self.bus.status(0x59410, rwg=True, extra=("$0b", "$0c", "$0d", "$0e"))
        if exc or tone_words != [0, 78643, 0, 78643]:
            raise RuntimeError(f"MOT RF preload failed: EXC={exc:#x}, FT0/AP0={tone_words}")
        check_muted(self.bus)
        ap0, = self.bus.read(("ap0",), rwg=True)
        if ap0 & 0xFFFFF:
            raise RuntimeError(f"MOT RF preload cleanup read back AP0={ap0:#x}")
        return tone_words

    def run(self, point):
        self.bus.load(point.rwg, rwg=True)
        self.bus.load(point.master)
        self.bus.write([START])
        time.sleep(point.duration * 4e-9 + 0.003)
        code = EPOCH_BASE + point.nonce
        expected = point.duration + STAMP_CYCLES
        for rwg, mark in ((False, 7), (True, 3)):
            extra = ("$0b", "$0c", "$10")
            if rwg:
                extra += ("$0d", "$0e")
            exc, _, (before, after, marker, *first) = self.bus.status(code, rwg=rwg, extra=extra)
            elapsed = (after - before) & 0xFFFFFFFF
            epoch_ok = not rwg or (first[0] == 0 and first[1] & 0xFFFFF == code)
            if exc or elapsed != expected or marker != mark or not epoch_ok:
                node = "RWG" if rwg else "Master"
                raise RuntimeError(f"{node} rejected {point.settle}: EXC={exc}, WCL={elapsed}/{expected}, "
                                   f"marker={marker}/{mark}, epoch={first}")
        return expected


def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true")
    mode.add_argument("--execute", action="store_true")
    parser.add_argument("--interface")
    parser.add_argument("--mac")
    parser.add_argument("--master-node", type=int)
    parser.add_argument("--rwg-node", type=int)
    parser.add_argument("--rwg-remote", type=int)
    parser.add_argument("--first", type=int, default=NOMINAL, help="settle time, in cycles")
    parser.add_argument("--points", type=int, default=100)
    parser.add_argument("--preload-rf", action="store_true",
                        help="read back the RB1 coefficients with all chassis-2 RF outputs muted")
    parser.add_argument("--compiler", type=Path, default=DEFAULT_EXE)
    args = parser.parse_args()
    if not 1 <= args.points <= 1024 or not 1 <= args.first <= 5_000_001 - args.points:
        parser.error("require 1–1024 points and all settle times in 1–5,000,000 cycles")
    if args.execute and (args.interface, args.mac, args.master_node, args.rwg_node, args.rwg_remote) != (
        INTERFACE, CHASSIS_MAC, 0, 2, REMOTE
    ):
        parser.error("explicitly supply eno1, chassis 2 MAC, Master 0, RWG 2 and Master remote 3")
    return args


def main():
    args = arguments()
    started = time.perf_counter()
    points = compile_scan(range(args.first, args.first + args.points), args.compiler,
                          secrets.randbelow(1024) if args.execute else 0)
    compile_ms = (time.perf_counter() - started) * 1000
    summary = {"points": len(points), "first_cycles": points[0].settle, "last_cycles": points[-1].settle,
               "batch_compile_ms": round(compile_ms, 3)}
    if args.preload_rf:
        key = ("hw-mot-preload", 0)
        [response] = scan([key], args.compiler)
        preload = checked_words(key, response)
        if [word for word in preload if word >> 24 == 0x22] != [0x22901111]:
            raise RuntimeError("MOT preload must leave all four PDM ports muted")
        summary["rf_preload_words"] = len(preload)
    if not args.execute:
        for shot in points:
            for core, image, remote in ((C_MAIN, shot.master, None), (C_RWG, shot.rwg, REMOTE)):
                assert image[-1] == 0x00E00000
                assert all(word >> 24 not in (0x18, 0x19, 0x20, 0x21, 0x22) for word in image)
                list(transmissions(download(core, image), remote))
        print(json.dumps({"dry_run": True, **summary}))
        return

    from oasm.rtmq2.intf import eth_intf

    [mute] = scan([("hw-rwg-mute", 0)], args.compiler)
    intf = eth_intf(args.interface, dst=args.mac)
    if intf.src.hex(":") != HOST_MAC:
        raise RuntimeError(f"unexpected host MAC {intf.src.hex(':')}")
    shot_ms = []
    with intf:
        bus = Bus(intf, args.master_node, args.rwg_remote, 0.5)
        validate_identity(bus, args.rwg_node, checked_words("hw-rwg-mute", mute))
        runner = VerifiedStageRunner(bus)
        if args.preload_rf:
            summary["rf_preload_ft0_ap0"] = runner.check_rf_preload(preload)
        with isolated_broadcast(bus):
            for point in points:
                started = time.perf_counter()
                runner.run(point)
                shot_ms.append((time.perf_counter() - started) * 1000)
        check_muted(bus)
    print(json.dumps({**summary, "validated": len(shot_ms), "shot_total_ms": round(sum(shot_ms), 3),
                      "shot_median_ms": round(statistics.median(shot_ms), 3),
                      "first_wcl_delta": points[0].duration + STAMP_CYCLES,
                      "last_wcl_delta": points[-1].duration + STAMP_CYCLES}))


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as failure:
        raise SystemExit(f"mot_on runner failed: {failure}") from failure
