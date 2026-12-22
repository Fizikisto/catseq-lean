#!/usr/bin/env python3
"""Chassis 2, Ethernet-addressed RT-Core probes. The default is entirely offline."""

import argparse
from contextlib import contextmanager
import json
import secrets
import statistics
import subprocess
import sys
import time
from pathlib import Path

from scan import DEFAULT_EXE, scan

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "oasm-dev"))
from oasm.dev.main import C_MAIN
from oasm.dev.rwg import C_RWG
from oasm.rtmq2 import asm, ich_dnld, mov, nop, pack_frame, rtlk_send, set_csr, setup, unpack_frame

INTERFACE = "eno1"
CHASSIS_MAC = "configure-local-chassis-mac"
HOST_MAC = "configure-local-host-mac"
NOP = 0x00D00000
CONSTANTS = (0x00200000, 0x012FFFFF)
START = 0x03F01000
MAILBOX = 0xFD0  # One word pair per tag, in Master's 8192-word SCP.
RF_OFF = 0x1111
TCS_STATUS = ("$08", "$09", "$0a")
CODE_BASE = 0x5A000
LINK_BASE = 0x60000
EPOCH_BASE = 0x5B000
CLIFF_COMMANDS = ("scan-scp-cliff", "scan-inshot-cliff")


def assemble(core, emit, *args):
    with asm as words:
        setup(core, dnld=0)
        emit(*args)
        return list(words)


def download(core, image):
    # Same halt/constant/PTR/clear sequence as tools/probe.py. Start separately.
    return [0x03B00001, 0x03800000, 0x02800000, 0x02900001,
            *CONSTANTS, 0x0A200000,
            *assemble(core, ich_dnld, image, 0),
            0x03D40003, 0x00F12000, 0x04800000, 0x04900000, 0x05D12000]


def relay(remote, words):
    payload = [*words, *([NOP] if len(words) % 2 else [])]
    return assemble(C_MAIN, rtlk_send, "id", 0, remote, 0, 0, payload)


def transmissions(words, remote=None):
    # OASM's register-mode AMK uses $01 for the full mask, including before
    # the first image is downloaded and when querying a powered-up board.
    words = [*CONSTANTS, *words]
    if remote is None:
        yield [*words, *([NOP] if len(words) % 2 else [])]
        return
    for offset in range(0, len(words), 128):
        batch = [*CONSTANTS, *relay(remote, words[offset:offset + 128])]
        yield [*batch, *([NOP] if len(batch) % 2 else [])]


def store(core, register, value):
    return assemble(core, set_csr, register, value)


def request_images(args):
    if args.command == "smoke-ich":
        modes = [("hw-rwg-mute", 0), ("hw-smoke", args.count)]
    elif args.command == "rwg-core-check":
        modes = [("hw-rwg-mute", 0), ("hw-rwg-check", 0)]
    elif args.command == "link-rtt":
        modes = [("hw-rwg-mute", 0), ("hw-link-rwg", 0)]
        if args.rwg_remote is not None:
            modes.extend(("hw-link-master", args.rwg_remote * 2048 + tag * 8) for tag in (0, 128))
    else:
        modes = [("hw-rwg-mute", 0)]
        # Preview the endpoints and midpoint; live trials use distinct codes.
        modes.extend((f"{cliff_mode(args)}-rwg", park * 1024)
                     for park in (args.low, (args.low + args.high) // 2, args.high))
    replies = scan(modes, args.compiler)
    return {key: checked_words(key, reply) for key, reply in zip(modes, replies, strict=True)}


def checked_words(request, reply):
    words = reply.get("words") if isinstance(reply, dict) else None
    if not isinstance(words, list) or not words or any(
        type(word) is not int or not 0 <= word < 1 << 32 for word in words
    ):
        raise RuntimeError(f"compiler rejected {request}: {reply}")
    return words


class Bus:
    def __init__(self, intf, master, remote, timeout):
        self.intf = intf
        self.master = master
        self.remote = remote
        self.timeout = timeout
        self.tag = 0x99000

    def write(self, words, *, rwg=False):
        for payload in transmissions(words, self.remote if rwg else None):
            self.intf.write(4, 0, self.master, 0, payload)
            if rwg:
                time.sleep(0.001)

    def master_read(self, registers, *, scratch_pairs=0):
        tag = self.tag
        self.tag += 16

        def query():
            if scratch_pairs:
                for index in range(2 * scratch_pairs):
                    set_csr("scp.mem", 2 * MAILBOX + index)
                    nop(7)
                    mov(registers[index], "scp.mem")
            rtlk_send("dd", 0, 0, tag, 1, registers)

        self.write(assemble(C_MAIN, query))
        count = (len(registers) + 1) // 2
        frames = {}
        deadline = time.monotonic() + self.timeout
        while len(frames) < count and time.monotonic() < deadline:
            _, packet = self.intf.dev.next()
            if not packet:
                time.sleep(0.0005)
                continue
            if (len(packet) < 60 or packet[:6] != self.intf.src
                    or packet[6:12] != self.intf.dst or packet[12:14] != b"\xfa\xce"):
                continue
            flag, channel, address, reply_tag, payload = unpack_frame(packet[46:60])
            if (flag, channel, address) == (3, 0, 0) and tag <= reply_tag < tag + count:
                frames[reply_tag] = payload
        if len(frames) != count:
            raise RuntimeError(f"Master directed read timed out ({len(frames)}/{count} frames)")
        return [value for _, pair in sorted(frames.items()) for value in pair][:len(registers)]

    def read(self, registers, *, rwg=False):
        if not rwg:
            return self.master_read(registers)
        cookie = secrets.randbits(31) | (1 << 31)
        payload = [item for register in registers for item in (register, cookie)]
        query = assemble(C_RWG, rtlk_send, "dd", 0, 0, MAILBOX, 1, payload)
        self.write(query, rwg=True)
        time.sleep(0.003)
        scratch = tuple(f"${0x20 + i:02x}" for i in range(len(payload)))
        result = self.master_read(scratch, scratch_pairs=len(registers))
        if any(word != cookie for word in result[1::2]):
            raise RuntimeError("RWG reply missing or stale in Master's SCP mailbox")
        return result[::2]

    def load(self, image, *, rwg=False):
        core = C_RWG if rwg else C_MAIN
        self.write(download(core, image), rwg=rwg)
        time.sleep(0.002)
        indices = (0, len(image) // 2, len(image) - 1)
        slots = ("$14", "$15", "$16")

        def inspect_cache():
            for index, slot in zip(indices, slots, strict=True):
                set_csr("ica", index)
                nop(7)
                mov(slot, "icd")

        self.write(assemble(core, inspect_cache), rwg=rwg)
        time.sleep(0.002)
        if self.read(slots, rwg=rwg) != [image[index] for index in indices]:
            raise RuntimeError(f"{'RWG' if rwg else 'Master'} ICH spot readback mismatch")

    def status(self, marker, *, rwg=False, extra=()):
        exc, result, done, *values = self.read((*TCS_STATUS, *extra), rwg=rwg)
        if done != marker:
            raise RuntimeError(f"{'RWG' if rwg else 'Master'} completion mismatch: 0x{done:08x}")
        return exc, result, values


def validate_identity(bus, rwg_node, mute):
    master_mac = bus.master_read(("mac.srl", "mac.srh", "mac.dsl", "mac.dsh", "nex.adr"))
    if master_mac[:4] != [0x84A7BC01, 0x60CF, 0x84A7BBFF, 0x60CF] or master_mac[4] & 0xFFFF != bus.master:
        raise RuntimeError(f"Master identity mismatch: {master_mac}")
    icf, tgm = bus.master_read(("icf", "scp.tgm"))
    if icf >> 31:
        raise RuntimeError("Master ICH secondary port is in DMA mode")
    if tgm >> 31 and MAILBOX <= tgm & 0xFFFFF < MAILBOX + 8:
        raise RuntimeError("Master has an active trigger on the probe's SCP mailbox")
    address, icf = bus.read(("nex.adr", "icf"), rwg=True)
    if address & 0xFFFF != rwg_node:
        raise RuntimeError(f"Remote {bus.remote} returned node {address & 0xFFFF}, expected {rwg_node}")
    if icf >> 31:
        raise RuntimeError("RWG ICH secondary port is in DMA mode")
    bus.write(mute, rwg=True)
    check_muted(bus)


def check_muted(bus):
    pdm, dds = bus.read(("pdm", "dds"), rwg=True)
    if pdm & 0x7777 != RF_OFF or dds & 0xF0000:
        raise RuntimeError(f"RWG RF mute readback failed: PDM=0x{pdm:08x} DDS=0x{dds:08x}")


def check_smoke(bus, image, count):
    for rwg in (False, True):
        bus.load(image, rwg=rwg)
        bus.write([START], rwg=rwg)
        # 65535 iterations fit comfortably inside this bound.
        time.sleep(max(0.003, count * 150e-9 + 0.002))
        exc, result, (before, after) = bus.status(0x534D, rwg=rwg, extra=("$0b", "$0c"))
        elapsed = (after - before) & 0xFFFFFFFF
        # Timer segment 11, increment and loop footer 5, branch 10/7.
        # The interval also includes the next WCL stamp (9 issue slots).
        expected = 26 * count + 6
        if exc != 0 or result != count or elapsed != expected:
            raise RuntimeError(f"smoke failed: RWG={rwg}, EXC=0x{exc:x}, "
                               f"count={result}/{count}, WCL delta={elapsed}/{expected}")
        print(json.dumps({"node": "RWG" if rwg else "Master", "exc": exc,
                          "count": result, "cycles": elapsed}))


def check_rwg(bus, image):
    bus.load(image, rwg=True)
    bus.write([START], rwg=True)
    time.sleep(0.003)
    exc, pdm, (dds, ap0, ape) = bus.status(0x5257, rwg=True, extra=("$0b", "$0c", "$0d"))
    if exc or pdm & 0x7777 != RF_OFF or dds & 0xF0000 or ap0 & 0xFFFFF or ape != 0x11000000:
        raise RuntimeError(f"RWG readback mismatch: EXC={exc:x}, PDM={pdm:x}, DDS={dds:x}, AP0={ap0:x}, APE={ape:x}")
    print(json.dumps({"exc": exc, "pdm": pdm, "dds": dds, "ap0": ap0, "ape": ape}))


def cliff_mode(args):
    return "hw-inshot" if args.command == "scan-inshot-cliff" else "hw-cliff"


def cliff_images(args, park, nonce):
    mode = cliff_mode(args)
    requests = [(f"{mode}-rwg", park * 1024 + nonce),
                (f"{mode}-master", args.rwg_remote * 1024 + nonce)]
    return [checked_words(request, response) for request, response in
            zip(requests, scan(requests, args.compiler), strict=True)]


@contextmanager
def isolated_broadcast(bus):
    rwg_bce, = bus.read(("nex.bce",), rwg=True)
    if rwg_bce & 1:
        raise RuntimeError("RWG broadcast propagation toward Master is enabled")
    saved, = bus.master_read(("nex.bce",))
    mask = 1 << bus.remote

    def configure(value):
        bus.write(store(C_MAIN, "nex.bce", value))
        readback, = bus.master_read(("nex.bce",))
        if readback != value:
            raise RuntimeError(f"NEX.BCE mismatch: 0x{readback:08x} != 0x{value:08x}")

    try:
        configure(mask)
        yield
    finally:
        configure(saved)


def check_cliff(bus, args):
    nonce_base = secrets.randbelow(1024)
    shots = 0

    def trial(park):
        nonlocal shots
        nonce = (nonce_base + shots) % 1024
        shots += 1
        code = CODE_BASE + nonce
        rwg_image, master_image = cliff_images(args, park, nonce)
        bus.load(rwg_image, rwg=True)
        bus.load(master_image)
        bus.write([START])
        time.sleep(0.003)
        master_exc, _, _ = bus.status(code)
        inshot = args.command == "scan-inshot-cliff"
        slots = ("$0b", "$0c", "$0d", "$0e") if inshot else ("$0b", "$0c")
        rwg_exc, cod, (before, after, *epoch) = bus.status(code, rwg=True, extra=slots)
        if inshot and (epoch[0] != 0 or epoch[1] & 0xFFFFF != EPOCH_BASE + nonce):
            raise RuntimeError(f"first barrier failed: EXC={epoch[0]:x}, COD={epoch[1]:x}")
        elapsed = (after - before) & 0xFFFFFFFF
        if master_exc or rwg_exc not in (0, 2) or cod & 0xFFFFF != code or not 0 < elapsed < 2048:
            raise RuntimeError(f"invalid SCP trial at {park}: EXC={master_exc:x}/{rwg_exc:x}, "
                               f"COD={cod:x}/{code:x}, WCL delta={elapsed}; check routing or TIM fallback")
        print(json.dumps({"park": park, "master_exc": master_exc, "rwg_exc": rwg_exc,
                          "rwg_wcl_elapsed": elapsed, **({"first_exc": epoch[0]} if inshot else {})}), flush=True)
        return rwg_exc == 2

    with isolated_broadcast(bus):
        low, high = args.low, args.high
        if trial(low) or not trial(high):
            raise RuntimeError("Scan interval does not bracket EXC[1]=0→1; change --low/--high")
        while high - low > 1:
            mid = (low + high) // 2
            if trial(mid):
                high = mid
            else:
                low = mid
        for _ in range(args.repeats):
            if trial(low) or not trial(high):
                raise RuntimeError("EXC[1] cliff failed endpoint repeat (unstable launch or link)")
        print(json.dumps({"last_aligned_park": low, "first_misaligned_park": high, "step_ps": 4000}))


LINK_TAGS = (0, 128)


def link_images(args, nonce_base):
    cases = [(tag, (nonce_base + offset * args.samples + i) % 1024)
             for offset, tag in enumerate(LINK_TAGS) for i in range(args.samples)]
    requests = [(mode, nonce if mode == "hw-link-rwg" else args.rwg_remote * 2048 + tag * 8 + nonce)
                for tag, nonce in cases for mode in ("hw-link-master", "hw-link-rwg")]
    programs = [checked_words(request, result) for request, result in
                zip(requests, scan(requests, args.compiler), strict=True)]
    return cases, programs


def check_link_rtt(bus, args, cases, programs):
    monitor_names = ("scp.tgm", "scp.cdm")
    saved = {rwg: bus.read(monitor_names, rwg=rwg) for rwg in (False, True)}
    records = []
    try:
        for index, (tag, nonce) in enumerate(cases):
            master, rwg = programs[2 * index:2 * index + 2]
            bus.load(rwg, rwg=True)
            bus.load(master)
            bus.write([START])
            time.sleep(0.003)
            marker = LINK_BASE + nonce
            exc, _, (before, after, magic, returned) = bus.status(
                marker, extra=("$0b", "$0c", "$0d", "$0e")
            )
            rwg_exc, observed, (rw_before, rw_after) = bus.status(
                marker, rwg=True, extra=("$0b", "$0c")
            )
            # The first WCL stamp is immediately before FRM.PL1; the
            # second is the first instruction after the matching wake.
            elapsed = (after - before) & 0xFFFFFFFF
            turnaround = ((rw_after - rw_before) & 0xFFFFFFFF) + 1
            if (exc or rwg_exc or magic != 0x52574732 or returned != observed
                    or observed & 0xFFFFF != marker or not turnaround < elapsed < 2048):
                raise RuntimeError(f"invalid backplane exchange: TAG={tag}, code={marker:#x}, "
                                   f"EXC={exc:#x}/{rwg_exc:#x}, ACK={magic:#x}/{returned:#x}, "
                                   f"RWG COD={observed:#x}, WCL delta={elapsed}/{turnaround}")
            records.append({"request_tag": tag, "code": marker, "ack_magic": magic,
                            "ack_code_word": returned, "rwg_cod": observed, "master_wcl_delta": elapsed,
                            "rtt_cycles": elapsed - 1, "rwg_turnaround_cycles": turnaround,
                            "master_exc": exc, "rwg_exc": rwg_exc})
    finally:
        for rwg, snapshot in saved.items():
            core = C_RWG if rwg else C_MAIN
            for name, value in zip(monitor_names, snapshot, strict=True):
                bus.write(store(core, name, value), rwg=rwg)
            if bus.read(monitor_names, rwg=rwg) != snapshot:
                raise RuntimeError(f"SCP monitor restoration failed for {'RWG' if rwg else 'Master'}")
    check_muted(bus)
    report = {"master_node": args.master_node, "rwg_node": args.rwg_node,
              "master_remote": args.rwg_remote, "ns_per_cycle": 4,
              "monitor_registers_restored": True, "rf_off_verified": True,
              "rwg_turnaround_cycles": sorted({row["rwg_turnaround_cycles"] for row in records}),
              "by_request_tag": {}}
    for tag in LINK_TAGS:
        results = [row["rtt_cycles"] for row in records if row["request_tag"] == tag]
        report["by_request_tag"][tag] = {
            "count": len(results), "min_cycles": min(results),
            "median_cycles": statistics.median(results), "max_cycles": max(results),
            "cycle_counts": {cycle: results.count(cycle) for cycle in sorted(set(results))},
        }
    print(json.dumps(report), flush=True)
    if args.output:
        with args.output.open("x") as f:
            json.dump({**report, "records": records}, f, indent=2)
            f.write("\n")


def dry_run(args, images):
    common = {"interface": args.interface, "destination_mac": args.mac, "master_node": args.master_node,
              "rwg_node": args.rwg_node, "master_remote": args.rwg_remote}
    print(json.dumps({"dry_run": True, **common, "remote_confirmed": args.rwg_remote is not None}))
    if args.command in CLIFF_COMMANDS:
        if args.rwg_remote is None:
            print("Master image omitted until --rwg-remote is supplied")
        for park in (args.low, (args.low + args.high) // 2, args.high):
            if args.rwg_remote is not None:
                rwg_image, master_image = cliff_images(args, park, 0)
                describe(args, f"Master park={park}", master_image)
            else:
                rwg_image = images[(f"{cliff_mode(args)}-rwg", park * 1024)]
            describe(args, f"RWG park={park}", rwg_image, rwg=True)
    elif args.command == "link-rtt":
        describe(args, "RWG responder", images[("hw-link-rwg", 0)], rwg=True)
        if args.rwg_remote is not None:
            for tag in (0, 128):
                words = images[("hw-link-master", args.rwg_remote * 2048 + tag * 8)]
                describe(args, f"Master request TAG={tag}", words)
    elif args.command == "smoke-ich":
        image = images[("hw-smoke", args.count)]
        describe(args, "Master", image)
        describe(args, "RWG", image, rwg=True)
    else:
        describe(args, "RWG", images[("hw-rwg-check", 0)], rwg=True)
    print(json.dumps({"rf_mute_words": [f"{word:08x}" for word in images[("hw-rwg-mute", 0)]]}))


def describe(args, label, image, *, rwg=False):
    words = download(C_RWG if rwg else C_MAIN, image)
    if rwg and args.rwg_remote is None:
        frame_count = None
    else:
        frame_count = 0
        for batch in transmissions(words, args.rwg_remote if rwg else None):
            for i in range(0, len(batch), 2):
                pack_frame(4, 0, args.master_node, 0, batch[i:i + 2])
                frame_count += 1
    print(json.dumps({"target": label, "ich_words": len(image), "rtlink_upload_frames": frame_count,
                      "words": [f"{word:08x}" for word in image]}))


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--dry-run", action="store_true", help="assemble and frame locally (default)")
    action.add_argument("--execute", action="store_true", help="send only after wiring and nodes are confirmed")
    parser.add_argument("--interface")
    parser.add_argument("--mac")
    parser.add_argument("--master-node", type=int)
    parser.add_argument("--rwg-node", type=int)
    parser.add_argument("--rwg-remote", type=int, help="Master physical egress for the confirmed RWG")
    parser.add_argument("--compiler", type=Path, default=DEFAULT_EXE)
    parser.add_argument("--timeout", type=float, default=0.5)
    commands = parser.add_subparsers(dest="command", required=True)
    smoke = commands.add_parser("smoke-ich")
    smoke.add_argument("--count", type=int, default=5, choices=range(1, 256), metavar="1..255")
    for command in CLIFF_COMMANDS:
        cliff = commands.add_parser(command)
        cliff.add_argument("--low", type=int, default=16)
        cliff.add_argument("--high", type=int, default=144)
        cliff.add_argument("--repeats", type=int, default=3)
    commands.add_parser("rwg-core-check")
    link = commands.add_parser("link-rtt")
    link.add_argument("--samples", type=int, default=50, help="exchanges per request TAG")
    link.add_argument("--output", type=Path, help="new JSON file for the per-exchange readbacks")
    args = parser.parse_args()
    if args.execute:
        if (args.interface, args.mac, args.master_node) != (INTERFACE, CHASSIS_MAC, 0):
            parser.error("execution requires explicit --interface eno1 --mac configure-local-chassis-mac --master-node 0")
        if args.rwg_node is None or args.rwg_remote is None:
            parser.error("execution requires explicitly confirmed --rwg-node and --rwg-remote")
    else:
        args.interface = args.interface or INTERFACE
        args.mac = args.mac or CHASSIS_MAC
        args.master_node = 0 if args.master_node is None else args.master_node
        args.rwg_node = 2 if args.rwg_node is None else args.rwg_node
    if args.rwg_remote is not None and not 2 <= args.rwg_remote <= 13:
        parser.error("--rwg-remote must be a Master backplane channel (2–13)")
    if not 1 <= args.rwg_node <= 12:
        parser.error("--rwg-node must be a functional node (1–12)")
    if not 0 < args.timeout <= 5:
        parser.error("--timeout must be in (0, 5] seconds")
    if args.command in CLIFF_COMMANDS and not (
        0 <= args.low < args.high <= 1024 and 1 <= args.repeats <= 20
    ):
        parser.error("require 0 <= low < high <= 1024 and 1 <= repeats <= 20")
    if args.command == "link-rtt":
        if not 1 <= args.samples <= 256:
            parser.error("--samples must be 1–256")
        if args.execute and args.output and (args.output.exists() or not args.output.parent.is_dir()):
            parser.error("--output must be a new file in an existing directory")
    return args


def main():
    args = parse_args()
    images = request_images(args)
    if not args.execute:
        dry_run(args, images)
        return

    from oasm.rtmq2.intf import eth_intf

    intf = eth_intf(args.interface, dst=args.mac)
    if intf.src.hex(":") != HOST_MAC:
        raise RuntimeError(f"unexpected host interface MAC {intf.src.hex(':')}")
    with intf:
        bus = Bus(intf, args.master_node, args.rwg_remote, args.timeout)
        validate_identity(bus, args.rwg_node, images[("hw-rwg-mute", 0)])
        if args.command == "smoke-ich":
            check_smoke(bus, images[("hw-smoke", args.count)], args.count)
        elif args.command == "rwg-core-check":
            check_rwg(bus, images[("hw-rwg-check", 0)])
        elif args.command == "link-rtt":
            check_link_rtt(bus, args, *link_images(args, secrets.randbelow(1024)))
        else:
            check_cliff(bus, args)
        check_muted(bus)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as failure:
        raise SystemExit(f"hardware probe failed: {failure}") from failure
