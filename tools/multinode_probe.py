#!/usr/bin/env python3
"""Exercise coded resume on the bundled four-node StdCohNode RTL model."""

import ctypes
from probe import HOLD, NOP, chi, clo, led, led_tcs, read_csr, veri

SCP = 0x0E
FRM = 0x0D
CODE = 0x242
BROADCAST = 0xFFFF


def select(csr, slot):
    return (csr << 24) | 0x880000 | slot


def write(csr, slot, word):
    return [select(csr, slot), chi(csr, word), clo(csr, word)]


def packet(first, second, dest=0, tag=0):
    route = 5 if dest == BROADCAST else 4
    header = (route << 41) | (dest << 20) | tag
    return header.to_bytes(6, "big") + first.to_bytes(4, "big") + second.to_bytes(4, "big")


def send(device, words, dest=0):
    words = [*words, *([NOP] if len(words) % 2 else [])]
    for i in range(0, len(words), 2):
        device.write(packet(*words[i:i + 2], dest))
        device.tick(180)


def inject(device, first, second, dest=0):
    data = packet(first, second, dest)
    ctypes.memmove(device._ibuf, data, len(data))
    device._lib.uart_fill(device._uart, len(data))


def experiment(code, *, park=0, staged=False, fallback=False, replay=None, island=False):
    device = veri.top("top", uart=14)
    try:
        send(device, write(0x0C, 0x21, 0xF))  # master NEX.BCE
        # Configure FRM once; its PL1 write will launch a broadcast.
        send(device, write(FRM, 3, BROADCAST) + write(FRM, 2, 0x500080)
             + write(FRM, 1, select(SCP, 3)) + [select(FRM, 0), chi(FRM, clo(SCP, code))])
        mask = 6 if fallback else 2
        timer = [chi(0x0F, 0), clo(0x0F, 220)] if fallback else []
        clear = [clo(2, replay), *([NOP] * 8), clo(2, mask)] if replay is not None else []
        # Match codedHoldWords, with optional instrumentation and TIM fallback.
        after_wake = [*([NOP] * 19), led(4)] if island else []
        image = [clo(2, 0), read_csr(6, 3), *write(SCP, 2, 0x80000000 | CODE), clo(2, mask),
                 *timer, led(1), *([NOP] * park), *clear, HOLD, led(8), *after_wake,
                 read_csr(6, 3), NOP, led_tcs(6), HOLD]
        boot = [0x03B00001, chi(3, 0), chi(2, 0), clo(2, 1), chi(7, 0)]
        for address, word in enumerate(image):
            boot.extend([clo(7, address), chi(8, word), clo(8, word)])
        boot.extend([0x03D40003, 0x00F12000, chi(4, 0), clo(4, 0), 0x05D12000])
        send(device, boot, BROADCAST)
        signals = [getattr(device, "LED" + (str(i) if i else "")) for i in range(4)]
        time = device.ns
        tick = device.tick
        inject(device, 0x03F01000, NOP, BROADCAST)
        epoch = time[0]
        edges = [[] for _ in signals]
        previous = [s[0] for s in signals]
        sent = False
        for _ in range(1200):
            tick(1)
            cycle = (time[0] - epoch + 3) // 4
            for i, signal in enumerate(signals):
                if signal[0] != previous[i]:
                    previous[i] = signal[0]
                    edges[i].append((cycle, signal[0]))
            if not sent and all(edges) and cycle >= max(lane[0][0] for lane in edges) + 8:
                if staged:
                    inject(device, led(4), clo(FRM, clo(SCP, code)))
                else:
                    inject(device, select(SCP, 3), clo(SCP, code), BROADCAST)
                sent = True
        return edges
    finally:
        device.close()


def check():
    ingress = experiment(CODE)
    assert [[val for _, val in lane] for lane in ingress] == [[1, 8, 0]] * 4
    assert [lane[1][0] - ingress[0][1][0] for lane in ingress] == [0, 17, 17, 17]
    print("matching ingress", ingress)

    issued = experiment(CODE, staged=True)
    assert [[val for _, val in lane] for lane in issued] == [[1, 4, 8, 0], *([[1, 8, 0]] * 3)]
    assert [lane[-2][0] - issued[0][1][0] for lane in issued] == [150, 151, 151, 151]
    print("matching master FRM, TAG=128", issued)

    lockstep = experiment(CODE, staged=True, island=True)
    assert [[val for _, val in lane] for lane in lockstep] == [
        [1, 4, 8, 4, 0], *([[1, 8, 4, 0]] * 3)]
    assert [lane[-2][0] - lane[-3][0] for lane in lockstep] == [20] * 4
    assert [lane[-2][0] - lockstep[0][-2][0] for lane in lockstep] == [0, 1, 1, 1]
    print("local ICH, 20-cycle island maintains release skew", lockstep)

    miss = experiment(CODE + 1, fallback=True)
    assert [[val for _, val in lane] for lane in miss] == [[1, 8, 0]] * 4
    assert all(lane[1][0] - lane[0][0] == 219 for lane in miss)
    print("nonmatching code, TIM fallback", miss)

    for park, expected in [(61, (66, 0)), (62, (67, 2))]:
        boundary = experiment(CODE, park=park)
        observed = [(lane[1][0] - lane[0][0], lane[-1][1]) for lane in boundary]
        assert observed == [expected] * 4, (park, observed)
        print(f"H boundary with {park} NOPs before H", observed)

    early = experiment(CODE, park=160)
    assert [[val for _, val in lane] for lane in early] == [[1, 8, 2]] * 4
    print("early matching code sets EXC[1]", early)

    cleared = experiment(CODE, park=160, replay=0, fallback=True)
    assert [[val for _, val in lane] for lane in cleared] == [[1, 8, 2]] * 4
    assert all(lane[1][0] - lane[0][0] == 219 for lane in cleared)
    print("disarm and re-arm clears pending, EXC remains sticky", cleared)

    rewrite = experiment(CODE, park=160, replay=2)
    assert [[val for _, val in lane] for lane in rewrite] == [[1]] * 4
    print("same enabled mask rewrite, sampled 1200 cycles", rewrite)


if __name__ == "__main__":
    check()
