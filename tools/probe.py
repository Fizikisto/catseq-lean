#!/usr/bin/env python3
"""Probe the bundled Verilated core with cache-fetched words and LED timing markers."""

import argparse
import ctypes
import sys
from pathlib import Path

OASM = Path(__file__).resolve().parents[2] / "oasm-dev"
sys.path.insert(0, str(OASM))
import veri

NOP = 0x00D00000
HOLD = 0x00E00000
PAUSE = 0x00F00000


def clo(csr, value):
    return (csr << 24) | 0x900000 | (value & 0xFFFFF)


def chi(csr, value):
    return (csr << 24) | 0x800000 | ((value >> 20) & 0xFFF)


def led(value):
    return clo(0x12, value)


def read_csr(dst, csr):
    return (dst << 24) | 0x100000 | csr


def led_tcs(src):
    return 0x12D5F000 | src


def frame(first, second):
    header = 4 << 41  # instruction frame to node 0, channel 0, TAG=0
    return header.to_bytes(6, "big") + first.to_bytes(4, "big") + second.to_bytes(4, "big")


def trace(words, cycles):
    device = veri.top("core", uart=14)
    # Halt, initialize the constant GPRs, and populate the instruction cache.
    download = [0x03B00001, chi(3, 0), chi(2, 0), clo(2, 1), 0x00200000, 0x012FFFFF, chi(7, 0)]
    for address, word in enumerate([*words, HOLD]):
        download.extend([clo(7, address), chi(8, word), clo(8, word)])
    # Preserve the normal bootstrap read/clear and choose entry PC 0.
    download.extend([0x03D40003, 0x00F12000, chi(4, 0), clo(4, 0), 0x05D12000])
    # Pack the release with the tail of setup, then sample from the first LED change.
    download.append(0x03F01000)
    if len(download) % 2:
        download.append(NOP)
    try:
        for i in range(0, len(download) - 2, 2):
            device.write(frame(*download[i : i + 2]))
            device.tick(250)
        start = frame(*download[-2:])
        ctypes.memmove(device._ibuf, start, len(start))
        device._lib.uart_fill(device._uart, len(start))
        led_port = device.LED
        time_port = device.ns
        tick = device.tick
        previous = led_port[0]
        edges = []
        for _ in range(cycles):
            tick(1)
            value = led_port[0]
            if value != previous:
                edges.append((time_port[0], value))
                previous = value
        assert edges, "no LED transitions after releasing the core"
        epoch = edges[0][0]
        assert all((ns - epoch) % 4 == 0 for ns, _ in edges)
        return [((ns - epoch) // 4, value) for ns, value in edges]
    finally:
        device.close()


def probe(name, words, expected):
    actual = trace(words, 300)
    assert actual == expected, (name, actual, expected)
    print(name, actual)


def boundaries():
    for n in [10, 15, 25, 40]:
        probe(f"TIM={n}", [clo(2, 4), led(1), chi(15, 0), clo(15, n), HOLD, led(8)],
              [(0, 1), (n + 2, 8)])
    for nops, resume, exc in [(11, 17, 0), (12, 17, 0), (13, 18, 2), (14, 19, 2)]:
        probe(f"H after {nops} filler cycles",
              [clo(2, 4), led(1), chi(15, 0), clo(15, 15)] + [NOP] * nops
              + [HOLD, led(8), read_csr(6, 3), NOP, led_tcs(6)],
              [(0, 1), (resume, 8), (resume + 3, exc)])
    # GLO sign-extends to 0xFFFAABBC. GHI preserves the low 20 bits.
    glo, ghi, shr = 0x062AABBC, 0x06140003, 0x07560614
    probe("GLO; GHI; read low bits",
          [led(1), glo, ghi, led_tcs(6)], [(0, 1), (3, 12)])
    for gap, hi in [(0, 15), (1, 3), (2, 3)]:
        probe(f"GLO; GHI; high-bit ALU read gap={gap}",
              [led(1), glo, ghi] + [NOP] * gap + [shr, NOP, led_tcs(7)],
              [(0, 1), (gap + 5, hi)])
    for gap, hi in [(0, 0), (1, 0), (2, 3), (3, 3)]:
        probe(f"CHI; CLO TIM; CSR read gap={gap}",
              [led(1), chi(15, 0x300000), clo(15, 25)] + [NOP] * gap
              + [read_csr(6, 15), NOP, shr, NOP, led_tcs(7)],
              [(0, 1), (gap + 7, hi)])
    probe("AMK register mask preserves unselected LED bits",
          [led(10), 0x06200005, 0x06140800, 0x07200004, 0x07140800, NOP, 0x12D70607],
          [(0, 10), (6, 0x8000000E)])
    probe("PTR-P taken", [led(1), 0x00F13004, led(2), led(3), led(4), led(5), led(6)],
          [(0, 1), (11, 5), (12, 6)])
    probe("PTR-P untaken", [led(1), 0x00F10004, led(2), led(3)],
          [(0, 1), (8, 2), (9, 3)])
    probe("PTR-P TCS mask taken",
          [led(1), 0x06200003, NOP, 0x00F30604, led(2), led(3), led(4), led(5), led(6)],
          [(0, 1), (13, 5), (14, 6)])
    probe("PTR-P TCS mask untaken",
          [led(1), 0x06200000, NOP, 0x00F30604, led(2), led(3)],
          [(0, 1), (10, 2), (11, 3)])
    for mode, extra in [(3, []), (0, [(10, 4)])]:
        probe(f"constant-time branch TCS mode={mode}",
              [led(1), 0x06200000 | mode, NOP, 0x00F30604, led(4), NOP, NOP, led(8)],
              [(0, 1), *extra, (13, 8)])
    probe("NOP-P", [led(1), PAUSE, led(2)], [(0, 1), (8, 2)])


def check_image(words, expected, exit_cycle):
    # The wrapper exposes LED as a timing marker. Remap the output writes to
    # LED and append an exit marker followed by the read-to-clear EXC value.
    observed = [(word & 0xFFFFFF) | 0x12000000 if word >> 24 == 0x18 else word for word in words]
    observed.extend([led(8), read_csr(6, 3), NOP, led_tcs(6)])
    epoch = expected[0][0]
    wave = [(cycle - epoch, level) for cycle, level in expected]
    wave.extend([(exit_cycle - epoch, 8), (exit_cycle - epoch + 3, 0)])
    actual = trace(observed, exit_cycle + 1000)
    assert actual == wave, (actual, wave)
    return actual


def pulse_image(path, t_load):
    data = path.read_bytes()
    assert len(data) % 4 == 0, "instruction image is not word aligned"
    words = [int.from_bytes(data[i : i + 4], "big") for i in range(0, len(data), 4)]
    expected = [(1, 1), (t_load + 1, 0), (t_load + 201, 1), (t_load + 241, 0)]
    print(path.name, check_image(words, expected, t_load + 242))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", type=Path)
    parser.add_argument("--t-load", type=int)
    args = parser.parse_args()
    if args.image is None:
        boundaries()
    elif args.t_load is None:
        parser.error("--image requires --t-load")
    else:
        pulse_image(args.image, args.t_load)
