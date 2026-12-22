"""Chassis 2 only. Print fixed diagnostic images before opting into their exact digest."""

import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import socket
import time

import hw_bus_probe as hw

# ISA Type-C and Type-A encodings, independent of production instruction selection.
PAUSE, HOLD = 0x00F00000, 0x00E00000
STAMP = [0x10880000, PAUSE, 0x0B100010]  # SFS WCL NOW, NOP P, CSR $0b WCL
DISARM = [0x02800000, 0x02900000]


def diagnostics():
    # Only FRM.PL0 (never trigger PL1) and the unlatched FT0 of SBG 0.
    for name, addr, select in (("pl0", 0x0D, 0x0D880001), ("ft0", 0x26, 0x25880000)):
        rd = addr << 24
        chi, clo = rd | 0x8005A5, rd | 0x934567
        dirty = [rd | 0x800123, rd | 0x954321, PAUSE]
        # Save the original word in $12. AMK $01 $12 restores all 32 bits.
        save = [select, PAUSE, 0x12100000 | addr]
        read_restore = [PAUSE, 0x09100000 | addr, PAUSE, rd | 0xD70112, PAUSE,
                        0x13100000 | addr]
        for case, body in {
            "pair": [chi, clo], "low": [clo], "pause": [chi, PAUSE, clo],
            "chi-read": [chi], "interposed": [chi, *DISARM, clo],
            "amk-low": [rd | 0xD30111, PAUSE, clo],
            "stamp": [chi, *STAMP, clo], "imm": [rd | 0xD30111],
            "xp": [rd | 0xD20112],  # full mask, X.P 1.2 = 16
        }.items():
            yield f"{name}-{case}", save + dirty + body + read_restore

    # TIM is numeric. AMK assignment uses mask 2.0, not the add mode of $01.
    for ticks in (10, 30, 100):
        for kind, body in {
            "baseline": [0x0F800000, 0x0F900000 | ticks, HOLD],
            "clo-h": [0x0F800000, 0x0FA00000 | ticks],
            "amk-h": [0x0FE12000 | ticks],
        }.items():
            yield f"timer-{ticks}-{kind}", [0x02900004, *STAMP, *body,
                                            0x10880000, PAUSE, 0x0C100010]

    # Drain a long timer (2^20 + 30 ticks), then measure just the second
    # interval. Always finish with a complete short assignment and drain.
    long_wait = [0x02900004, 0x0F800001, 0x0F90001E, HOLD]
    reset = [0x0F800000, 0x0F90001E, HOLD]
    for kind, body in {
        "low": [0x0F90001E, HOLD], "clo-h": [0x0FA0001E],
        "amk-h": [0x0FE1201E], "pair": reset,
    }.items():
        yield f"timer-after-long-{kind}", [*long_wait, *STAMP, *body,
                                           0x10880000, PAUSE, 0x0C100010, *reset]


def cases():
    for index, (name, body) in enumerate(diagnostics()):
        marker = 0x51000 + index
        image = [*DISARM, *body, 0x08100003, *DISARM, 0x0A200000 | marker, HOLD]
        yield name, (marker, image)


def run(bus, name, marker, image, rwg):
    bus.load(image, rwg=rwg)
    bus.write([hw.START], rwg=rwg)
    time.sleep(0.015 if name.startswith("timer-after-long") else 0.004)
    timer = name.startswith("timer")
    extra = ("$0b", "$0c") if timer else ("$12", "$13")
    exc, word, (before, after) = bus.status(marker, rwg=rwg, extra=extra)
    result = (after - before) & 0xFFFFFFFF if timer else f"{word:08x}"
    print(json.dumps(dict(node=2 if rwg else 0, case=name, exc=exc, result=result,
                          before=before, after=after)), flush=True)
    if exc or (not timer and before != after):
        raise RuntimeError(f"exception or failed register restoration in {name}")


def exclusive():
    if socket.gethostname().split(".")[0] != "configure-local-lab-host":
        raise RuntimeError("configure the local lab host before using hardware")
    index = socket.if_nametoindex(hw.INTERFACE)
    for row in Path("/proc/net/packet").read_text().splitlines()[1:]:
        fields = row.split()
        if int(fields[4]) in (0, index) and int(fields[3], 16) in (3, 0xFACE):
            raise RuntimeError("interface already in use by a packet socket")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-run", action="store_true")
    mode.add_argument("--execute", metavar="DRY_RUN_SHA256")
    parser.add_argument("--nonce", required=True, type=int, choices=range(1024), metavar="0..1023")
    args = parser.parse_args()
    args.master_node, args.rwg_node, args.rwg_remote = 0, 2, 3
    args.compiler, args.samples, args.output = hw.DEFAULT_EXE, 3, None
    links, programs = hw.link_images(args, args.nonce)
    requests = [("hw-rwg-mute", 0), ("hw-rwg-check", 0)]
    mute, check = [hw.checked_words(req, row) for req, row in
                   zip(requests, hw.scan(requests, args.compiler), strict=True)]
    suite = dict(cases())
    manifest = dict(interface=hw.INTERFACE, mac=hw.CHASSIS_MAC, nodes=[0, 2], remote=3,
                    mute=mute, check=check, links=links, programs=programs, suite=suite)
    digest = hashlib.sha256(json.dumps(manifest, sort_keys=True).encode()).hexdigest()
    if args.dry_run:
        for rwg in (False, True):
            core, remote = (hw.C_RWG, 3) if rwg else (hw.C_MAIN, None)
            images = [im for name, (_, im) in suite.items() if rwg or not name.startswith("ft0")]
            for image in images + programs[int(rwg)::2] + ([check] if rwg else []):
                list(hw.transmissions(hw.download(core, image), remote))
        print(json.dumps(manifest))
        print(digest)
        return
    if args.execute != digest:
        parser.error("dry-run image digest mismatch")

    from oasm.rtmq2.intf import eth_intf
    with open("/run/lock/catseq-eno1.lock", "a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        exclusive()
        intf = eth_intf(hw.INTERFACE, dst=hw.CHASSIS_MAC)
        if intf.src.hex(":") != hw.HOST_MAC:
            raise RuntimeError("host identity mismatch")
        with intf:
            bus = hw.Bus(intf, 0, 3, 0.5)
            hw.validate_identity(bus, 2, mute)
            try:
                hw.check_rwg(bus, check)
                print(json.dumps(dict(verified=digest)), flush=True)
                hw.check_link_rtt(bus, args, links, programs)
                for rwg in (False, True):
                    for name, (marker, image) in suite.items():
                        if rwg or not name.startswith("ft0"):
                            run(bus, name, marker, image, rwg)
            finally:
                bus.write(mute, rwg=True)
                hw.check_muted(bus)
                hw.check_rwg(bus, check)
                hw.check_muted(bus)


if __name__ == "__main__":
    main()
