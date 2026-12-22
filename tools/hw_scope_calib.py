#!/usr/bin/env python3
"""RWG 2 calibration using a Rigol DHO4804 over VXI-11. Offline by default."""
import argparse
from decimal import Decimal, InvalidOperation, ROUND_HALF_UP
from itertools import count
import json
from pathlib import Path
import secrets
import socket
import struct
import sys
import time

import numpy as np

from hw_bus_probe import (
    Bus, CHASSIS_MAC, C_MAIN, C_RWG, DEFAULT_EXE, EPOCH_BASE, HOST_MAC, START,
    check_muted, checked_words, download, isolated_broadcast, store, transmissions, validate_identity,
)
from scan import scan

SCOPE_IP = None  # Supply the local instrument address before using hardware.
CORE = 395183


def u32(*values):
    return struct.pack(f"!{len(values)}I", *values)


def opaque(data):
    return u32(len(data)) + data + bytes(-len(data) % 4)


def recv_exact(connection, length):
    result = bytearray()
    while len(result) < length:
        chunk = connection.recv(length - len(result))
        if not chunk:
            raise EOFError("instrument closed the RPC socket")
        result.extend(chunk)
    return result


class Vxi11:
    def __init__(self, host):
        if not host:
            raise RuntimeError("Configure SCOPE_IP before using hardware")
        self.sequence = count(1)
        with socket.create_connection((host, 111), timeout=4) as mapper:
            port, = struct.unpack("!I", self.rpc(mapper, 100000, 2, 3, u32(CORE, 1, 6, 0)))
        if not port:
            raise RuntimeError("scope does not register a VXI-11 TCP service")
        self.connection = socket.create_connection((host, port), timeout=5)
        try:
            error, self.link, _, self.max_receive = struct.unpack(
                "!4I", self.core(10, u32(1, 0, 3000) + opaque(b"inst0"))
            )
            if error:
                raise RuntimeError(f"VXI-11 create_link error {error}")
        except (OSError, EOFError, RuntimeError, struct.error):
            self.connection.close()
            raise

    def rpc(self, connection, program, version, method, arguments):
        xid = next(self.sequence)
        request = u32(xid, 0, 2, program, version, method, 0, 0, 0, 0) + arguments
        connection.sendall(u32(0x80000000 | len(request)) + request)
        reply = bytearray()
        while True:
            fragment, = struct.unpack("!I", recv_exact(connection, 4))
            length = fragment & 0x7FFFFFFF
            if length + len(reply) > 2_000_000:
                raise RuntimeError("unexpectedly large VXI-11 response")
            reply.extend(recv_exact(connection, length))
            if fragment >> 31:
                break
        accepted = struct.unpack_from("!5I", reply)
        offset = 20 + ((accepted[4] + 3) & ~3)
        if accepted[:3] != (xid, 1, 0) or struct.unpack_from("!I", reply, offset)[0]:
            raise RuntimeError("VXI-11 RPC request rejected")
        return bytes(reply[offset + 4:])

    def core(self, method, arguments):
        return self.rpc(self.connection, CORE, 1, method, arguments)

    def write(self, command):
        message = (command + "\n").encode("ascii")
        error, written = struct.unpack("!2I", self.core(11, u32(self.link, 3000, 3000, 8) + opaque(message)))
        if error or written != len(message):
            raise RuntimeError(f"{command}: VXI-11 write error {error}, wrote {written}")

    def query_bytes(self, command):
        self.write(command)
        result = bytearray()
        while True:
            response = self.core(12, u32(self.link, min(self.max_receive or 65536, 65536), 3000, 3000, 0, 0))
            error, reason, size = struct.unpack_from("!3I", response)
            if error:
                raise RuntimeError(f"{command}: VXI-11 read error {error}")
            if len(response) < 12 + size or len(result) + size > 1_000_000:
                raise RuntimeError(f"{command}: invalid VXI-11 read length")
            result.extend(response[12:12 + size])
            if reason & 6:
                return bytes(result)
            if not size:
                raise RuntimeError(f"{command}: empty VXI-11 reply before end")

    def query(self, command):
        return self.query_bytes(command).decode("ascii").strip()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        try:
            self.core(23, u32(self.link))
        finally:
            self.connection.close()


def inspect(scope):
    identity = scope.query("*IDN?")
    if identity.split(",")[1:2] != ["DHO4804"]:
        raise RuntimeError(f"unsupported oscilloscope: {identity}")
    channels = {
        n: {key: scope.query(f":CHAN{n}:{query}?") for key, query in (
            ("display", "DISP"), ("coupling", "COUP"), ("impedance", "IMP"), ("probe", "PROB"),
        )} for n in range(1, 5)
    }
    return {"identity": identity, "channels": channels}


def configure(scope, channels, scale=2e-7):
    scope.write(":STOP")
    scope.write(f":ACQ:TYPE NORM;:TIM:SCAL {scale:g};:TIM:OFFS 0;:ACQ:MDEP AUTO")
    scope.write(":TRIG:MODE EDGE;:TRIG:COUP DC;:TRIG:EDGE:SLOP POS")
    for ch in channels:
        scope.write(f":CHAN{ch}:IMP OMEG;:CHAN{ch}:COUP DC;:CHAN{ch}:PROB 1;"
                    f":CHAN{ch}:SCAL 1;:CHAN{ch}:OFFS -1.5;:CHAN{ch}:INV OFF;:CHAN{ch}:BWL OFF")
        if scope.query(f":CHAN{ch}:IMP?") != "OMEG":
            raise RuntimeError(f"scope CH{ch} is not high-impedance")
    error = scope.query(":SYST:ERR?")
    if int(error.split(",", 1)[0]):
        raise RuntimeError(f"scope setup: {error}")


def arm(scope, channel):
    scope.write(f":STOP;:TRIG:EDGE:SOUR CHAN{channel};:TRIG:EDGE:LEV 1.35;:SING")
    deadline = time.monotonic() + 2
    while time.monotonic() < deadline:
        if scope.query(":TRIG:STAT?") == "WAIT":
            return
        time.sleep(0.02)
    raise RuntimeError(f"scope did not arm for CH{channel}")


def captured(scope, seconds):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        if scope.query(":TRIG:STAT?") == "STOP":
            return True
        time.sleep(0.015)
    return False


def ieee_block(data):
    if data[:1] != b"#" or len(data) < 3:
        raise RuntimeError(f"scope returned a malformed IEEE block: {data[:24]!r}")
    digits = int(data[1:2])
    start = digits + 2
    size = int(data[2:start])
    if not digits or len(data) < start + size:
        raise RuntimeError("scope waveform block is truncated")
    return data[start:start + size]


def waveform(scope, channel):
    scope.write(f":WAV:SOUR CHAN{channel};:WAV:MODE RAW;:WAV:FORM BYTE;:WAV:STAR 1")
    memory = int(float(scope.query(":ACQ:MDEP?")))
    if not 100 <= memory <= 100000:
        raise RuntimeError(f"unsupported oscilloscope memory depth: {memory}")
    scope.write(f":WAV:STOP {memory}")
    pre = [float(x) for x in scope.query(":WAV:PRE?").split(",")]
    fmt, mode, size, _, dt, x0, xi, dv, y0, yi = pre
    if fmt != 0 or mode != 2 or not 100 <= size <= 100000 or dt <= 0 or dv <= 0:
        raise RuntimeError(f"unsupported scope waveform preamble: {pre}")
    raw = np.frombuffer(ieee_block(scope.query_bytes(":WAV:DATA?")), dtype=np.uint8).astype(float)
    if raw.size != int(size):
        raise RuntimeError(f"scope returned {raw.size} of {int(size)} samples")
    return (np.arange(raw.size) - xi) * dt + x0, (raw - y0 - yi) * dv


def digital_edge(t, v):
    before = (t > -250e-9) & (t < -25e-9)
    after = (t > 30e-9) & (t < 200e-9)
    if min(before.sum(), after.sum()) < 10:
        raise RuntimeError(f"digital capture missing baseline or plateau: {len(t)} samples, "
                           f"span {t[0]*1e9:.1f} to {t[-1]*1e9:.1f} ns, "
                           f"{before.sum()} baseline and {after.sum()} plateau samples")
    base = np.median(v[before])
    top = np.median(v[after])
    if not 2.4 < top - base < 4.2:
        raise RuntimeError(f"no valid 3.3 V marker, height={top - base:.3f} V")
    mid = (base + top) / 2
    edges = np.flatnonzero((v[:-1] < mid) & (v[1:] >= mid) & (abs(t[:-1]) < 25e-9))
    if edges.size != 1:
        raise RuntimeError("digital marker has no unique 50% crossing")
    i = edges[0]
    return float(t[i] + (mid - v[i]) / (v[i + 1] - v[i]) * (t[i + 1] - t[i])), float(top - base)


def images(requests, compiler):
    return {request: checked_words(request, reply)
            for request, reply in zip(requests, scan(requests, compiler), strict=True)}


def validate_images(programs):
    for (mode, packed), words in programs.items():
        if mode not in ("hw-scope-rf", "hw-scope-guard"):
            continue
        pdm_writes = [word for word in words if word >> 24 == 0x22]
        if pdm_writes != [0x22901111, 0x22901110, 0x22901111]:
            raise RuntimeError(f"{mode}: expected only one bounded RF0 enable region")
        gap = packed % 32
        cycle = 0
        strobes, ap0_writes = [], []
        for word in words:
            if word == 0x21D70606:
                strobes.append(cycle)
            if word >> 20 == 0x2B9:
                ap0_writes.append(cycle)
                if word & 0xFFFFF > 78643:
                    raise RuntimeError(f"{mode}: amplitude exceeds 0.15")
            cycle += 7 if word == 0x00F00000 else 1
        if not gap:
            if len(strobes) != 1:
                raise RuntimeError(f"{mode}: expected one onset strobe")
            continue
        first, second = strobes
        write, = [at for at in ap0_writes if first < at < second]
        expected = (24, gap) if mode == "hw-scope-guard" else (gap, gap - 2)
        if (second - first, write - first) != expected:
            raise RuntimeError(f"{mode}: encoded strobe or AP0 timing is inconsistent")


def run_shot(bus, words, marker):
    bus.load(words, rwg=True)
    bus.write([START], rwg=True)
    time.sleep(0.003)
    exc, _, _ = bus.status(marker, rwg=True)
    if exc:
        raise RuntimeError(f"RWG EXC=0x{exc:08x}")


def mapping(scope, bus, requests, enabled):
    configure(scope, enabled)
    found = []
    for pin in (1, 0):
        nonce = pin + 1
        key = "hw-scope-digital", 32 * pin + 64 * nonce
        for channel in enabled:
            arm(scope, channel)
            run_shot(bus, requests[key], 0x59100 + nonce)
            if captured(scope, 0.45):
                t, v = waveform(scope, channel)
                edge, height = digital_edge(t, v)
                found.append((pin, channel, edge, height))
            else:
                scope.write(":STOP")
    if len(found) != 1:
        raise RuntimeError(f"could not uniquely identify IO1 from two candidate marks: {found}")
    pin, digital, _, height = found[0]
    rf, = [ch for ch in enabled if ch != digital]
    print(json.dumps({"pin": pin, "mark_bit": 16 + pin, "io_channel": digital, "rf_channel": rf,
                      "digital_height_v": height}), flush=True)
    return pin, digital, rf


def set_rf_input(scope, io, rf):
    if scope.query(f":CHAN{io}:IMP?") != "OMEG":
        raise RuntimeError("scope trigger channel must remain at 1 megohm")
    scope.write("*CLS")
    scope.write(f":CHAN{rf}:SCAL 0.1;:CHAN{rf}:OFFS 0;:CHAN{rf}:IMP FIFT;:CHAN{rf}:COUP DC")
    if scope.query(f":CHAN{rf}:IMP?") != "FIFT":
        raise RuntimeError("RF0 50-ohm termination was not confirmed")
    error = scope.query(":SYST:ERR?")
    if int(error.split(",", 1)[0]):
        raise RuntimeError(f"RF scope setup: {error}")


def rf_capture(scope, bus, words, io, rf, *, edge_mode=None):
    if scope.query(f":CHAN{rf}:IMP?") != "FIFT":
        raise RuntimeError("RF0 50-ohm termination changed")
    # Upload and check while RF is muted, then arm just before starting.
    bus.load(words, rwg=True)
    arm(scope, io)
    bus.write([START], rwg=True)
    if not captured(scope, 1.2):
        raise RuntimeError(f"no matching oscilloscope trigger on CH{io}")
    control = edge_mode in ("fall", "phase-reset")
    expected_fte = 0x11000010 if control else 0
    expected_pdm = 0x1111 if edge_mode == "phase-pdm" else 0x1110
    registers = ("$0b", "$0c", "$0d")
    if edge_mode:
        registers += ("$0e",)
    exc, pdm, (dds, a0, ft0, *fte) = bus.status(
        0x59300 if edge_mode else 0x59200, rwg=True, extra=registers
    )
    if (exc or pdm & 0x7777 != expected_pdm or dds & 0xF0000 or not 0 < a0 <= 78643
            or ft0 != 0x33333333 or (fte and fte[0] != expected_fte)):
        raise RuntimeError(f"invalid RF shot registers: EXC={exc:#x}, PDM={pdm:#x}, "
                           f"DDS={dds:#x}, AP0={a0:#x}, FT0={ft0:#x}, FTE={fte!r}")
    io_trace, rf_trace = waveform(scope, io), waveform(scope, rf)
    if not np.allclose(io_trace[0], rf_trace[0], atol=1e-13, rtol=0):
        raise RuntimeError("scope channels returned separate sampling grids")
    return io_trace[0], io_trace[1], rf_trace[1]


def plateau_fit(t, v, start, stop, frequency=50e6):
    mask = (t > start) & (t < stop)
    tt = t[mask]
    if tt.size < 8:
        raise RuntimeError("too few samples in RF fit window")
    phase = 2 * np.pi * frequency * tt
    matrix = np.column_stack((np.cos(phase), np.sin(phase), np.ones(tt.size)))
    coef, *_ = np.linalg.lstsq(matrix, v[mask], rcond=None)
    return float(np.hypot(*coef[:2]))


def onset(t, v):
    from scipy.signal import hilbert

    before = (t > -280e-9) & (t < -120e-9)
    after = (t > 320e-9) & (t < 530e-9)
    dt = float(t[1] - t[0])
    if dt > 1e-9 or before.sum() < 16 or after.sum() < 16:
        raise RuntimeError(f"scope acquisition insufficient, dt={dt:g}")
    center = float(np.mean(v[before]))
    clean = v - center
    env = abs(hilbert(clean))
    noise = float(np.median(env[before]))
    high = float(np.median(env[after]))
    half = (noise + high) / 2
    edges = np.flatnonzero((env[:-1] < half) & (env[1:] >= half) &
                           (t[:-1] > -90e-9) & (t[:-1] < 450e-9))
    body = clean[after]
    spec = abs(np.fft.rfft(body * np.hanning(body.size), n=8192))
    freqs = np.fft.rfftfreq(8192, dt)
    frequency = float(freqs[np.argmax(spec[1:]) + 1])
    fit = plateau_fit(t, v, 320e-9, 530e-9)
    if high < 0.002 or high < 6 * noise or not 47e6 <= frequency <= 53e6 or fit < 0.65 * high or not edges.size:
        raise RuntimeError(f"no valid 50 MHz RF plateau: envelope={high:.6g} V, noise={noise:.6g} V, "
                           f"peak={frequency / 1e6:.3f} MHz, fit={fit:.6g} V")
    for i in edges:
        if np.median(env[i:i + round(12e-9 / dt)]) >= half:
            frac = (half - env[i]) / (env[i + 1] - env[i])
            return float(t[i] + frac * dt), frequency, high
    raise RuntimeError("RF half-envelope crossing did not persist")


def gap_result(t, io, rf, delay, gap, guard, reference):
    first_edge, _ = digital_edge(t, io)
    relative = t - first_edge - delay
    second = (24 if guard else gap) * 4e-9
    first = plateau_fit(relative, rf, 5e-9, second - 3e-9)
    next_ = plateau_fit(relative, rf, second + 15e-9, second + 95e-9)
    first_ratio, second_ratio = first / reference, next_ / reference
    return {"first_ratio": first_ratio, "second_ratio": second_ratio,
            "ok": 0.42 <= first_ratio <= 0.68 and 0.78 <= second_ratio <= 1.22}


def passing_boundary(rows):
    ordered = sorted(rows, key=lambda row: row["cycles"])
    if any(any(sample["ok"] != row["valid"] for sample in row["ratios"]) for row in ordered):
        return None
    first_pass = next((i for i, row in enumerate(ordered) if row["valid"]), None)
    if first_pass is None or first_pass == 0 or not all(row["valid"] for row in ordered[first_pass:]):
        return None
    fails, passes = ordered[first_pass - 1]["cycles"], ordered[first_pass]["cycles"]
    if passes != fails + 1:
        return None
    return {"last_failing": fails, "first_passing": passes}


def measure(scope, bus, requests, pin, io, rf, args):
    from hw_bus_probe import check_muted

    set_rf_input(scope, io, rf)
    run_shot(bus, requests["hw-scope-init", 0], 0x59000)
    check_muted(bus)
    c_DLY, = bus.read(("cds.dly",), rwg=True)
    records = []
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)

    def capture(mode, gap, label):
        t, gpio, output = rf_capture(scope, bus, requests[mode, 32 * pin + gap], io, rf)
        if args.output:
            np.savez_compressed(args.output / f"{label}.npz", t=t, gpio=gpio, rf=output)
        return t, gpio, output

    for trial in range(args.samples):
        t, gpio, output = capture("hw-scope-rf", 0, f"onset_{trial:02}")
        io_edge, height = digital_edge(t, gpio)
        rf_edge, frequency, peak = onset(t - io_edge, output)
        records.append({"delay_ps": rf_edge * 1e12, "peak_hz": frequency,
                        "gpio_v": height, "envelope_v": peak, "sample_ps": (t[1] - t[0]) * 1e12})
        if trial == 0 or (trial + 1) % 10 == 0:
            print(json.dumps({"onset_captured": trial + 1, **records[-1]}), flush=True)

    delays = np.array([r["delay_ps"] for r in records])
    mean = float(delays.mean())
    report = {"pin": pin, "io_channel": io, "rf_channel": rf, "cds_dly": c_DLY,
              "delay_ps": mean, "stdev_ps": float(np.std(delays, ddof=1)) if len(delays) > 1 else None,
              "range_ps": float(np.ptp(delays)), "nearest_cycles": round(mean / 4000),
              "residual_ps": mean - 4000 * round(mean / 4000), "records": records}
    print(json.dumps({key: value for key, value in report.items() if key != "records"}), flush=True)
    if args.output:
        (args.output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")

    reference = float(np.median([item["envelope_v"] for item in records]))
    for scan_kind, mode in (() if args.skip_gaps else
                            (("commit_gap", "hw-scope-rf"), ("post_strobe_write_age", "hw-scope-guard"))):
        rows = []
        for gap in range(20, 5, -1):
            fitted = []
            for rep in range(args.gap_repeats):
                t, gpio, output = capture(mode, gap, f"{scan_kind}_{gap:02}_{rep}")
                fitted.append(gap_result(t, gpio, output, mean * 1e-12, gap, mode == "hw-scope-guard", reference))
            row = {"cycles": gap, "valid": all(x["ok"] for x in fitted), "ratios": fitted}
            print(json.dumps({"scan": scan_kind, **row}), flush=True)
            rows.append(row)
        report[scan_kind] = rows
        report[f"{scan_kind}_boundary"] = passing_boundary(rows)
        print(json.dumps({"scan": scan_kind, "boundary": report[f"{scan_kind}_boundary"]}), flush=True)
        if args.output:
            (args.output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")


EDGE_MODES = ("fall", "phase-reset", "phase-sbg", "phase-pdm")


def validate_edge_images(programs):
    for (mode, packed), words in programs.items():
        if mode.removeprefix("hw-scope-") not in EDGE_MODES:
            continue
        pdm = mode.endswith("-pdm")
        width = 168 if mode.endswith("-fall") else 64
        period = 150 + packed % 32
        expected_edges = [0, width] if width == 168 else [0, width, period, period + width]
        edge_opcodes = (0x21D70606, 0x21D70600 if pdm else 0x21D70607)
        ticks, transitions, pdm_writes, writes = 0, [], {}, []
        for word in words:
            if word in edge_opcodes:
                transitions.append((ticks, word))
            if word >> 24 == 0x22:
                pdm_writes[ticks] = word
            if word >> 20 == 0x2B9:
                amplitude = word & 0xFFFFF
                if amplitude not in (0, 78643):
                    raise RuntimeError(f"{mode}: unexpected AP0 word {word:08x}")
                writes.append((ticks, amplitude))
            ticks += 7 if word == 0x00F00000 else 1
        start = transitions[0][0]
        if ([t - start for t, _ in transitions] != expected_edges or
                [x for _, x in transitions] != list(edge_opcodes) * (len(expected_edges) // 2)):
            raise RuntimeError(f"{mode}: mixed commit layout mismatch {transitions}")
        if any(word not in (0x22901110, 0x22901111) for word in pdm_writes.values()):
            raise RuntimeError(f"{mode}: unexpected PDM source")
        if pdm:
            if [pdm_writes.get(t + 1) for t, _ in transitions] != [0x22901110, 0x22901111] * 2:
                raise RuntimeError("PDM issue slots do not follow the marker by one cycle")
        else:
            if sum(word == 0x22901110 for word in pdm_writes.values()) != 1:
                raise RuntimeError("expected one RF0 enable region")
            for index, (t, _) in enumerate(transitions[1:], start=1):
                expected = 0 if index % 2 else 78643
                if (t - 3, expected) not in writes:
                    raise RuntimeError("AP0 not staged at the checked offset")


def crossing(t, v, level, expected, rising, radius, persistence):
    direction = 1 if rising else -1
    signal = direction * (v - level)
    candidates = np.flatnonzero((signal[:-1] < 0) & (signal[1:] >= 0) &
                                (np.abs(t[:-1] - expected) <= radius))
    persist = max(1, round(persistence / (t[1] - t[0])))
    for index in candidates:
        if np.median(signal[index + 1:index + 1 + persist]) >= 0:
            ratio = -signal[index] / (signal[index + 1] - signal[index])
            return float(t[index] + ratio * (t[index + 1] - t[index]))
    raise RuntimeError(f"no persistent crossing within {radius * 1e9:g} ns of {expected * 1e9:g} ns")


def carrier_fit(t, rf, lo, hi, frequency=50e6):
    mask = (lo < t) & (t < hi)
    if mask.sum() < 24:
        raise RuntimeError("incomplete carrier-fit window")
    angles = 2 * np.pi * frequency * t[mask]
    basis = np.column_stack((np.cos(angles), np.sin(angles), np.ones(angles.size)))
    coef, *_ = np.linalg.lstsq(basis, rf[mask], rcond=None)
    amp = float(np.hypot(*coef[:2]))
    error = float(np.sqrt(np.mean((rf[mask] - basis @ coef) ** 2)))
    if amp <= .02 or error > .15 * amp:
        raise RuntimeError(f"{frequency / 1e6:g} MHz carrier fit failed (peak {amp:g} V, rms residual {error:g} V)")
    return amp, float(np.degrees(np.arctan2(-coef[1], coef[0])))


def wrap_degrees(angle):
    return (angle + 180) % 360 - 180


def edge_results(t, gpio, rf, mode, residue):
    from scipy.signal import hilbert

    io0, height = digital_edge(t, gpio)
    t = t - io0
    high_window = (t > 60e-9) & (t < 150e-9)
    quiet_window = (t > -250e-9) & (t < -80e-9)
    io_level = float(np.median(gpio[quiet_window]) + height / 2)
    rf = rf - float(np.mean(rf[quiet_window]))
    env = np.abs(hilbert(rf))
    rf_level = float((np.median(env[high_window]) + np.median(env[quiet_window])) / 2)
    width = (168 if mode == "fall" else 64) * 4e-9
    period = (150 + residue) * 4e-9
    digital = [0.0, crossing(t, gpio, io_level, width, False, 10e-9, 6e-9)]
    centers = [0.0, width]
    if mode != "fall":
        centers += [period, period + width]
        digital += [crossing(t, gpio, io_level, center, rising, 10e-9, 6e-9)
                    for center, rising in zip(centers[2:], (True, False), strict=True)]
    rf_edges = [crossing(t, env, rf_level, center, index % 2 == 0, 140e-9, 10e-9)
                for index, center in enumerate(centers)]
    first_amp, phase0 = carrier_fit(t, rf, rf_edges[0] + 45e-9, rf_edges[1] - 35e-9)
    differences = [1e9 * (r - d) for r, d in zip(rf_edges, digital, strict=True)]
    data = {"mode": mode, "residue": residue, "edge_skews_ns": differences,
            "io_width_ns": (digital[1] - digital[0]) * 1e9,
            "rf_width_ns": (rf_edges[1] - rf_edges[0]) * 1e9,
            "width_change_ns": differences[1] - differences[0], "first_amplitude_v": first_amp}
    if mode != "fall":
        amp, phase1 = carrier_fit(t, rf, rf_edges[2] + 45e-9, rf_edges[3] - 35e-9)
        phase = wrap_degrees(phase1 - phase0)
        expect = wrap_degrees(-72 * residue) if mode == "phase-reset" else 0
        data.update({"phase_deg": phase, "expected_phase_deg": expect,
                     "phase_residual_deg": wrap_degrees(phase - expect), "second_amplitude_v": amp})
        if mode == "phase-pdm":
            quiet = (t > rf_edges[1] + 55e-9) & (t < rf_edges[2] - 55e-9)
            peaks = [float(np.max(np.abs(rf[np.abs(t - edge) < 40e-9]))) for edge in rf_edges]
            data["quiet_peak_v"] = float(np.max(np.abs(rf[quiet])))
            data["transition_peak_ratio"] = [
                value / (first_amp if index < 2 else amp) for index, value in enumerate(peaks)
            ]
    return data


def distribution(values):
    return {"mean": float(np.mean(values)), "sd": float(np.std(values, ddof=1)) if len(values) > 1 else None,
            "range": float(np.ptp(values)), "min": min(values), "max": max(values)}


def measure_edges(scope, bus, requests, pin, io, rf, args):
    from hw_bus_probe import check_muted

    set_rf_input(scope, io, rf)
    run_shot(bus, requests["hw-scope-init", 0], 0x59000)
    check_muted(bus)
    cds_dly, = bus.read(("cds.dly",), rwg=True)
    if cds_dly != 0x000B7D5C:
        raise RuntimeError(f"CDS.DLY changed since the baseline: {cds_dly:#x}")
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    results = []
    report = {"cds_dly": cds_dly, "rf_mark_issue_offset_cycles_for_pdm": 1, "records": results}

    def save():
        if args.output:
            (args.output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")

    def capture(mode, residue, rep):
        words = requests[f"hw-scope-{mode}", 32 * pin + residue]
        t, gpio, rf_voltage = rf_capture(scope, bus, words, io, rf, edge_mode=mode)
        if args.output:
            np.savez_compressed(args.output / f"{mode}_{residue}_{rep:02}.npz", t=t, gpio=gpio, rf=rf_voltage)
        row = edge_results(t, gpio, rf_voltage, mode, residue)
        results.append(row)
        if args.samples <= 5:
            print(json.dumps(row), flush=True)

    for rep in range(args.samples):
        capture("fall", 0, rep)
    report["fall"] = {
        "rise_skew_ns": distribution([row["edge_skews_ns"][0] for row in results]),
        "fall_skew_ns": distribution([row["edge_skews_ns"][1] for row in results]),
        **{key: distribution([row[key] for row in results])
           for key in ("io_width_ns", "rf_width_ns", "width_change_ns")},
    }
    save()
    print(json.dumps({"fall": report["fall"]}), flush=True)
    phase_summary = {}
    for mode in EDGE_MODES[1:]:
        stats = []
        for residue in range(5):
            start = len(results)
            for rep in range(args.phase_repeats):
                capture(mode, residue, rep)
            rows = results[start:]
            residuals = distribution([x["phase_residual_deg"] for x in rows])
            target = rows[0]["expected_phase_deg"]
            stats.append({"residue": residue, "expected_deg": target,
                          "measured_deg": wrap_degrees(target + residuals["mean"]),
                          "residual_deg": residuals})
        phase_summary[mode] = stats
        report["phase"] = phase_summary
        if mode == "phase-pdm":
            rows = [row for row in results if row["mode"] == mode]
            rises = [row["edge_skews_ns"][i] for row in rows for i in (0, 2)]
            falls = [row["edge_skews_ns"][i] for row in rows for i in (1, 3)]
            report["pdm"] = {
                "rise_skew_ns": distribution(rises), "fall_skew_ns": distribution(falls),
                "same_issue_rise_skew_ns": distribution([skew - 4 for skew in rises]),
                "same_issue_fall_skew_ns": distribution([skew - 4 for skew in falls]),
                "quiet_peak_v": distribution([row["quiet_peak_v"] for row in rows]),
                "max_transition_peak_ratio": max(max(row["transition_peak_ratio"]) for row in rows),
            }
        save()
        print(json.dumps({"mode": mode, "phase": stats, "pdm": report.get("pdm")}), flush=True)


def cross_edges(t, ttl, rf):
    from scipy.signal import hilbert

    digital, height = digital_edge(t, ttl)
    t = t - digital
    dt = float(t[1] - t[0])
    baseline = (t > -350e-9) & (t < -120e-9)
    if dt > 1e-9 or baseline.sum() < 24 or t[-1] < 950e-9:
        raise RuntimeError(f"insufficient cross-board acquisition, dt={dt:g} s")
    env = abs(hilbert(rf - np.mean(rf[baseline])))
    # Estimate the plateau from an 80 ns window anywhere in the bounded
    # capture. Several carrier periods keep the threshold clear of a spike.
    width = round(80e-9 / dt)
    smooth = np.convolve(env, np.ones(width) / width, mode="same")
    active = (t > -70e-9) & (t < 2200e-9)
    plateau = float(np.max(smooth[active]))
    noise = float(np.median(env[baseline]))
    if plateau <= 0.02 or plateau < 8 * noise:
        raise RuntimeError(f"no small-signal RF plateau, {plateau:g} V vs {noise:g} V baseline")
    rise = crossing(t, env, (plateau + noise) / 2, 1065e-9, True, 1135e-9, 12e-9)
    amp, _ = carrier_fit(t, rf, rise + 70e-9, rise + 280e-9)
    if not 0.8 * plateau < amp < 1.2 * plateau:
        raise RuntimeError(f"RF fit and envelope disagree, {amp:g}/{plateau:g} V")
    return {"skew_ns": rise * 1e9, "peak_v": amp, "ttl_height_v": height, "sample_ps": dt * 1e12}


def validate_cross_images(requests, pin, nonces):
    mask = (16 << (pin % 2)) + pin // 2
    low = 0x18D00000 | (mask << 8)
    high = low | mask
    if [word for word in requests["hw-scope-master-line", pin] if word >> 24 == 0x18] != [low, high, low]:
        raise RuntimeError(f"Master line check changed the mask for TTL{pin}")
    for nonce in nonces:
        master = requests["hw-scope-cross-master", pin * 1024 + nonce]
        rwg = requests["hw-scope-cross-rwg", nonce]
        if [word for word in master if word >> 24 == 0x18] != [low, high, low]:
            raise RuntimeError(f"Master emits writes outside its TTL{pin} calibration pulse")
        if [word for word in rwg if word >> 24 == 0x22] != [0x22901111, 0x22901110, 0x22901111]:
            raise RuntimeError("cross-board image changed the RF0 mute/enable sequence")
        if [word & 0xFFFFF for word in rwg if word >> 20 == 0x2B9] != [0, 78643, 0, 0]:
            raise RuntimeError("cross-board image changed the bounded AP0 sequence")
        strobes = [i for i, word in enumerate(rwg) if word == 0x21D70707]
        hold = rwg.index(0x00E00000)
        if (len(strobes) != 3 or strobes[1] != hold + 1
                or [word for word in rwg[:strobes[-1]] if word >> 24 == 7]
                != [0x07200001, 0x07140000]):
            raise RuntimeError("RF0 strobe must use the preserved mask immediately after SCP wake")
        if any(word >> 24 in (0x18, 0x19) for word in rwg):
            raise RuntimeError("cross-board image must not drive RWG digital output")


def measure_cross(scope, bus, requests, pin, nonces, output):
    if [scope.query(f":CHAN{ch}:DISP?") for ch in (1, 2, 3, 4)] != ["1", "1", "0", "0"]:
        raise RuntimeError("cross-board fixture requires CH1 and CH2 enabled")
    scope.write("*CLS")
    configure(scope, [1], scale=5e-7)
    scope.write(":ACQ:MDEP 10000;:TRIG:SWE NORM")
    set_rf_input(scope, 1, 2)
    direction, = bus.master_read(("dio.dir",))
    if direction & (0xFF << (pin // 8 * 8)):
        raise RuntimeError(f"Master TTL{pin}'s 8-pin direction group must be configured as output")
    bus.load(requests["hw-scope-master-line", pin])
    arm(scope, 1)
    bus.write([START])
    observed = captured(scope, 1.2)
    exc, _, _ = bus.status(0x59400)
    if not observed or exc:
        raise RuntimeError(f"Master TTL{pin} line check failed: CH1 triggered={observed}, EXC={exc:#x}")
    t, digital = waveform(scope, 1)
    _, height = digital_edge(t, digital)
    if abs(float(np.median(digital[t > 800e-9]))) > 0.4:
        raise RuntimeError(f"Master TTL{pin} did not return low on CH1")
    print(json.dumps({"master_pin": pin, "marker_height_v": height}), flush=True)
    cds_dly, = bus.read(("cds.dly",), rwg=True)
    if cds_dly != 0x000B7D5C:
        raise RuntimeError(f"CDS.DLY changed since the same-board baseline: {cds_dly:#x}")
    run_shot(bus, requests["hw-scope-init", 0], 0x59000)
    check_muted(bus)
    monitor_registers = ("scp.tgm", "scp.cdm")
    saved = bus.read(monitor_registers, rwg=True)
    if output:
        output.mkdir(parents=True, exist_ok=False)
    rows = []
    try:
        with isolated_broadcast(bus):
            for i, nonce in enumerate(nonces):
                bus.load(requests["hw-scope-cross-rwg", nonce], rwg=True)
                bus.load(requests["hw-scope-cross-master", pin * 1024 + nonce])
                arm(scope, 1)
                bus.write([START])
                if not captured(scope, 1.2):
                    raise RuntimeError(f"no Master TTL{pin} trigger on shot {i}")
                marker = EPOCH_BASE + nonce
                master_exc, _, _ = bus.status(marker)
                rwg_exc, pdm, (dds, ap0, ft0, fte, cod) = bus.status(
                    marker, rwg=True, extra=("$0b", "$0c", "$0d", "$0e", "$0f"))
                if (master_exc or rwg_exc or pdm & 0x7777 != 0x1110 or dds & 0xF0000
                        or (ap0, ft0, fte, cod & 0xFFFFF) != (78643, 0x33333333, 0x11000010, marker)):
                    raise RuntimeError(f"cross-board register mismatch on shot {i}: EXC={master_exc}/{rwg_exc}, "
                                       f"PDM={pdm:#x}, DDS={dds:#x}, AP0={ap0:#x}, "
                                       f"FT0={ft0:#x}, FTE={fte:#x}, COD={cod:#x}")
                t, ttl = waveform(scope, 1)
                rf_t, rf = waveform(scope, 2)
                if not np.allclose(t, rf_t, atol=1e-13, rtol=0):
                    raise RuntimeError("scope channels returned separate sampling grids")
                if output:
                    np.savez_compressed(output / f"cross_{i:02}.npz", t=t, ttl=ttl, rf=rf)
                rows.append({**cross_edges(t, ttl, rf), "code": marker, "cod": cod,
                             "master_exc": master_exc, "rwg_exc": rwg_exc})
    finally:
        for name, value in zip(monitor_registers, saved, strict=True):
            bus.write(store(C_RWG, name, value), rwg=True)
        if bus.read(monitor_registers, rwg=True) != saved:
            raise RuntimeError("RWG SCP monitor restoration failed")
    check_muted(bus)
    skew = distribution([row["skew_ns"] for row in rows])
    report = {"master_pin": pin, "cds_dly": cds_dly, "samples": len(rows),
              "master_ttl_issue_after_send_cycles": 1,
              "skew_ns": skew, "records": rows}
    if output:
        (output / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "records"}), flush=True)


CALIBRATION_COMMANDS = ("cross-trig-skew", "fall-skew", "phase-continuity")
CALIBRATION_FLAG = 1 << 40
CALIBRATION_WIDTH = 200
PHASE_GAPS = tuple(gap for gap in range(17, 24) if gap % 5)
AP0_MAX = 78643
FULL_SCALE_AP0 = 524287
PHASE_MHZ = 53
RISING_REFERENCE_NS = 8.117
CYCLE_NS = 4.0
TTL2_MASK = 0x11  # ISA nibble encoding of TTL mask 0x4.
RF0_COMMIT = 0x21D70707
PDM_OFF = 0x22901111
PDM_RF0 = 0x22901110
CLEANUP_KEY = ("hw-scope-clean", CALIBRATION_FLAG)
MASTER_LINE_KEY = ("hw-scope-master-line", 2)
WAKE_GUARD_OPS = (0x00F30503, 0x00F30402, 0x00F30103)
RELOAD_EDGE_MODE = "hw-scope-cross-rwg-reload"


def calibration_amplitude(value):
    try:
        amplitude = Decimal(value)
    except InvalidOperation as failure:
        raise argparse.ArgumentTypeError("amp must be a decimal fraction of full scale") from failure
    if not amplitude.is_finite() or not 0 < amplitude <= Decimal("0.15"):
        raise argparse.ArgumentTypeError("amp must be positive and at most 0.15 FS")
    code = int((amplitude * FULL_SCALE_AP0).to_integral_value(rounding=ROUND_HALF_UP))
    if not 0 < code <= AP0_MAX:
        raise argparse.ArgumentTypeError("amp rounds outside the usable AP0 range")
    return code


def calibration_requests(command, shots, amp, first_nonce, *, phase_reload=False):
    if not 0 < amp <= AP0_MAX:
        raise ValueError("calibration AP0 exceeds the 0.15 FS ceiling or is zero")
    if phase_reload and command != "cross-trig-skew":
        raise ValueError("--phase-reload is available only for cross-trig-skew")
    configurations = [(path, gap) for path in ("sbg", "pdm") for gap in PHASE_GAPS]
    if command != "phase-continuity":
        configurations = [("edge", 0)]
    if not 1 <= shots <= 1024 // len(configurations):
        raise ValueError(f"shots per configuration must be 1–{1024 // len(configurations)}")
    cases = []
    for path, gap in configurations:
        for _ in range(shots):
            nonce = (first_nonce + len(cases)) % 1024
            packed = CALIBRATION_FLAG + (amp << 15) + nonce
            rwg_mode = ("hw-scope-fall-skew" if command == "fall-skew" else "hw-scope-cross-rwg")
            if phase_reload:
                rwg_mode = RELOAD_EDGE_MODE
            elif path != "edge":
                rwg_mode = f"hw-scope-phase-{path}"
            cases.append((path, gap, nonce, ("hw-scope-cross-master", packed),
                          (rwg_mode, packed + (gap << 10))))
    return cases


def calibration_timeline(words, start):
    """Track the successful epoch path; the common TIM wait is identical on both nodes."""
    cycle = 0
    while start < len(words):
        word = words[start]
        yield cycle, word
        if word == WAKE_GUARD_OPS[2]:
            cycle += 10
            start += 3  # Skip the RF-disabled park.
        else:
            cycle += 7 if word == 0x00F00000 or word in WAKE_GUARD_OPS[:2] else 1
            start += 1


def validate_calibration_images(programs, cases, amp):
    cleanup = programs[CLEANUP_KEY]
    expected_zeroes = [word for i in range(128) for word in
                       (0x25880000 | i, 0x2B800000, 0x2B900000)]
    if (cleanup[:5] != [0x02900000, 0x22800000, PDM_OFF, 0x20800000, 0x20900000]
            or cleanup[-1] != 0x25880000
            or [word for word in cleanup[:-1] if word >> 24 in (0x25, 0x2B)] != expected_zeroes
            or cleanup[-8:] != [0x07201111, 0x07140000, 0x00D00000, RF0_COMMIT,
                                0x00F00000, 0x00F00000, 0x00F00000, 0x25880000]):
        raise RuntimeError("calibration cleanup does not zero and latch all AP0 banks")

    for path, gap, nonce, master_key, rwg_key in cases:
        master, rwg = programs[master_key], programs[rwg_key]
        start_master = max(i for i, word in enumerate(master) if word >> 20 == 0x0D9) + 1
        start_rwg = rwg.index(0x00E00000) + 1
        master_slots = list(calibration_timeline(master, start_master))
        rwg_slots = list(calibration_timeline(rwg, start_rwg))
        ttl = [(at, word) for at, word in master_slots if word >> 24 == 0x18]
        low = 0x18D00000 | (TTL2_MASK << 8)
        if (len(ttl) != 3 or [word for _, word in ttl] != [low, low | TTL2_MASK, low]
                or ttl[2][0] - ttl[1][0] != CALIBRATION_WIDTH):
            raise RuntimeError("scope marker must be an 800 ns TTL2 pulse")
        guard = [0x06200000 | (EPOCH_BASE + nonce), 0x00D00000, 0x05430E06, 0x04430D00,
                 *WAKE_GUARD_OPS, 0x02900000, 0x00E00000]
        guard_at = rwg.index(WAKE_GUARD_OPS[0])
        if rwg[guard_at - 4:guard_at + 5] != guard:
            raise RuntimeError("common-epoch guard changed")
        if any(word >> 24 in (0x18, 0x19) for word in rwg):
            raise RuntimeError("common-epoch RWG shot changes a native GPIO")
        ft0 = ((50 if path == "edge" else PHASE_MHZ) * (1 << 32) + 125) // 250
        if [word for word in rwg if word >> 24 == 0x26] != [
                0x26800000 | (ft0 >> 20), 0x26900000 | (ft0 & 0xFFFFF)]:
            raise RuntimeError("calibration FT0 does not match the requested baseband frequency")
        reload = rwg_key[0] == RELOAD_EDGE_MODE
        fte = [(at, word) for at, word in rwg_slots if word >> 24 == 0x25]
        expected_fte_words = [0x25880000, 0x25800110, 0x25900010 if reload else 0x25900000]
        if reload:
            expected_fte_words += [0x25800110, 0x25900000]
        if [word for _, word in fte] != expected_fte_words:
            raise RuntimeError("calibration FTE reload bits differ from the requested phase mode")
        ap0 = [(at, word & 0xFFFFF) for at, word in rwg_slots if word >> 20 == 0x2B9]
        expected_ap0 = {"edge": [0, amp, 0, 0], "sbg": [0, amp, 0, amp, 0, 0], "pdm": [amp, 0]}
        if [value for _, value in ap0] != expected_ap0[path] or any(value > AP0_MAX for _, value in ap0):
            raise RuntimeError("calibration AP0 staging or amplitude is unsafe")
        strobes = [at for at, word in rwg_slots if word == RF0_COMMIT]
        for at, _ in ap0:
            previous = max((t for t in strobes if t < at), default=at - 14)
            if at - previous < 14:
                raise RuntimeError("calibration AP0 writes during the 14-cycle hold")
        if any(b - a < 14 for a, b in zip(strobes, strobes[1:])):
            raise RuntimeError("calibration PAR_UPD strobes violate the 14-cycle hold")
        pdm = [(at, word) for at, word in rwg_slots if word >> 24 == 0x22]
        if path == "pdm":
            if [word for _, word in pdm] != [PDM_OFF, PDM_RF0, PDM_OFF, PDM_RF0, PDM_OFF, PDM_OFF]:
                raise RuntimeError("expected two timed RF0-only PDM windows")
            edges = [at for at, _ in pdm[1:-1]]
        else:
            if [word for _, word in pdm] != [PDM_OFF, PDM_RF0, PDM_OFF]:
                raise RuntimeError("expected one RF0-only PDM region")
            edges = strobes[1:-1]
            for i, edge in enumerate(edges[1:], 1):
                if (edge - 3, amp if i % 2 == 0 else 0) not in ap0:
                    raise RuntimeError("AP0 does not apply at the intended SBG edge")
        expected = [0, CALIBRATION_WIDTH]
        if path != "edge":
            if gap not in PHASE_GAPS:
                raise RuntimeError("phase gap must be 17–23 cycles and nonzero modulo 5")
            expected += [CALIBRATION_WIDTH + gap, 2 * CALIBRATION_WIDTH + gap]
        if (len(edges) != len(expected) or [at - edges[0] for at in edges] != expected
                or edges[0] != ttl[1][0]):
            raise RuntimeError(f"epoch pulse anchors differ for {path}/{gap}: TTL {ttl}, RF {edges}")
        if reload:
            pof = [(at, word) for at, word in rwg_slots if word >> 24 == 0x24]
            if (len(pof) != 1 or pof[0][1] != 0x24900000 or pof[0][0] >= strobes[0]
                    or len(strobes) != 4 or fte[2][0] >= strobes[0]
                    or [at - edges[0] for at, _ in fte[3:]] != [21, 22]):
                raise RuntimeError("reload probe must latch POF=0 at rise and clear reload after the hold")


def count_calibration_frames(programs):
    """Assemble the ICH downloads and direct cleanup without opening either device."""
    count = 0
    for key, words in programs.items():
        master = key == MASTER_LINE_KEY or key[0] == "hw-scope-cross-master"
        if key != CLEANUP_KEY:
            words = download(C_MAIN if master else C_RWG, words)
        for payload in transmissions(words, None if master else 3):
            if not payload or len(payload) % 2:
                raise RuntimeError(f"invalid RTLink payload for {key}")
            count += len(payload) // 2
    return count


def calibration_edges(t, ttl, rf, gap=0):
    from scipy.signal import hilbert

    ttl_on, height = digital_edge(t, ttl)
    t = t - ttl_on
    dt = float(t[1] - t[0])
    quiet = (-350e-9 < t) & (t < -120e-9)
    if not 0 < dt <= 0.55e-9 or quiet.sum() < 24 or t[-1] < 950e-9:
        raise RuntimeError(f"need a 2 GSa/s capture with baseline and both edges, dt={dt:g} s")
    width = CALIBRATION_WIDTH * CYCLE_NS * 1e-9
    ttl_off = crossing(t, ttl, float(np.median(ttl[quiet]) + height / 2), width, False, 16e-9, 6e-9)
    envelope = np.abs(hilbert(rf - np.mean(rf[quiet])))
    smooth_width = round(80e-9 / dt)
    average = np.convolve(envelope, np.ones(smooth_width) / smooth_width, mode="same")
    active_window = (-90e-9 < t) & (t < min(2200e-9, t[-1] - 100e-9))
    noise, plateau = float(np.median(envelope[quiet])), float(np.max(average[active_window]))
    if plateau <= 0.02 or plateau < 8 * noise:
        raise RuntimeError(f"no valid RF plateau, {plateau:g} V vs {noise:g} V baseline")
    half = (noise + plateau) / 2
    rf_on = crossing(t, envelope, half, 1055e-9, True, 1145e-9, 12e-9)
    rf_off = crossing(t, envelope, half, rf_on + width, False, 45e-9, 10e-9)
    amp, pre = carrier_fit(t, rf, rf_on + 90e-9, rf_off - 90e-9,
                           frequency=(PHASE_MHZ if gap else 50) * 1e6)
    if not 0.8 * plateau < amp < 1.2 * plateau:
        raise RuntimeError("RF fit and envelope disagree")
    skew_on, skew_off = rf_on * 1e9, (rf_off - ttl_off) * 1e9
    width_distortion = skew_off - skew_on
    result = {"skew_on_ns": skew_on, "skew_off_ns": skew_off,
              "delta_width_ns": width_distortion,
              "same_board_fall_inferred_ns": RISING_REFERENCE_NS + width_distortion,
              "trig_skew_ns": skew_on - RISING_REFERENCE_NS,
              "trig_skew_cycles": (skew_on - RISING_REFERENCE_NS) / CYCLE_NS,
              "first_amplitude_v": amp, "sample_ps": dt * 1e12}
    if gap:
        rf_on2 = crossing(t, envelope, half, rf_on + width + gap * CYCLE_NS * 1e-9,
                          True, 28e-9, 12e-9)
        rf_off2 = crossing(t, envelope, half, rf_on2 + width, False, 45e-9, 10e-9)
        if not rf_off < rf_on2 or t[-1] < rf_off2 + 50e-9:
            raise RuntimeError("capture did not resolve the full muted gap and Burst 2")
        gap_center = (t > rf_off + 15e-9) & (t < rf_on2 - 15e-9)
        if gap_center.sum() < 24:
            raise RuntimeError("insufficient samples in the steady part of the muted gap")
        gap_envelope = float(np.median(envelope[gap_center]))
        if gap_envelope >= 0.25 * plateau:
            raise RuntimeError("RF envelope remained high during the muted gap")
        # Both fits use the same time origin, so phase comparison extrapolates Burst 1.
        amp2, post = carrier_fit(t, rf, rf_on2 + 90e-9, rf_off2 - 90e-9, frequency=PHASE_MHZ * 1e6)
        if not 0.8 * amp < amp2 < 1.2 * amp:
            raise RuntimeError("Burst 2 does not recover the Burst 1 amplitude")
        phase = wrap_degrees(post - pre)
        result.update(phase_residual_deg=phase, phase_residual_ps=phase * 1e6 / (360 * PHASE_MHZ),
                      second_amplitude_v=amp2, gap_envelope_v=gap_envelope)
    return result


def calibration_summary(command, rows):
    if command != "phase-continuity":
        fields = ("skew_on_ns", "skew_off_ns", "delta_width_ns", "same_board_fall_inferred_ns",
                  "trig_skew_ns", "trig_skew_cycles")
        summary = {field: distribution([row[field] for row in rows]) for field in fields}
        summary["trigSkew_Master0_to_RWG2"] = {
            "ns": summary.pop("trig_skew_ns"), "cycles": summary.pop("trig_skew_cycles"),
        }
        # A sub-half-cycle range rules out two groups separated by a full cycle.
        summary["no_observed_4ns_slip"] = all(summary[field]["range"] < CYCLE_NS / 2
                                             for field in ("skew_on_ns", "skew_off_ns"))
        return {"rising_reference_ns": RISING_REFERENCE_NS, **summary}

    table = []
    for path in ("sbg", "pdm"):
        for gap in PHASE_GAPS:
            phases = np.array([row["phase_residual_deg"] for row in rows
                               if (row["path"], row["off_cycles"]) == (path, gap)])
            mean = float(np.degrees(np.angle(np.exp(1j * np.radians(phases)).mean())))
            sd = float(np.std(wrap_degrees(phases - mean), ddof=1)) if len(phases) > 1 else None
            ps_per_degree = 1e6 / (360 * PHASE_MHZ)
            table.append({"path": path, "off_cycles": gap, "phase_mean_deg": mean, "phase_sd_deg": sd,
                          "phase_mean_ps": mean * ps_per_degree,
                          "phase_sd_ps": None if sd is None else sd * ps_per_degree,
                          "phase_coherent": sd is not None and abs(mean) <= 10 and sd <= 5})
    return {"frequency_mhz": PHASE_MHZ, "coherence_limits_deg": {"mean_abs": 10, "sample_sd": 5},
            "comparison": table}


def calibration_muted(bus):
    pdm, dds, ap0 = bus.read(("pdm", "dds", "ap0"), rwg=True)
    if pdm & 0x7777 != 0x1111 or dds != 0 or ap0 & 0xFFFFF:
        raise RuntimeError(f"RWG2 shutdown readback failed: PDM={pdm:#x}, DDS={dds:#x}, AP0={ap0:#x}")


def arm_calibration_shot(scope, bus, programs, master_key, rwg_key, code):
    for attempt in range(3):
        bus.write(store(C_RWG, "scp.cod", 0), rwg=True)
        bus.load(programs[rwg_key], rwg=True)
        bus.load(programs[master_key])
        if scope.query(":CHAN1:IMP?") != "OMEG" or scope.query(":CHAN2:IMP?") != "FIFT":
            raise RuntimeError("scope terminations changed")
        arm(scope, 1)
        bus.write([START])
        if captured(scope, 2.0):
            return attempt
        scope.write(":STOP")
        bus.write(programs[CLEANUP_KEY], rwg=True)
        calibration_muted(bus)
        try:
            master_exc = f"{bus.status(code)[0]:#x}"
        except RuntimeError as failure:
            master_exc = str(failure)
        print(json.dumps({"missed_scope_trigger": code, "attempt": attempt + 1,
                          "master_status": master_exc, "rf_off_verified": True}), flush=True)
    raise RuntimeError(f"no Master TTL2 trigger after three attempts for epoch {code:#x}")


def measure_calibration(scope, bus, programs, cases, args):
    state = inspect(scope)
    if [ch for ch, x in state["channels"].items() if x["display"] == "1"] != [1, 2]:
        raise RuntimeError("enable only CH1 Master 0 TTL2 and CH2 RWG 2 RF0")
    configure(scope, [1], scale=5e-7)
    scope.write(":TIM:OFFS 1e-6;:ACQ:MDEP 10000;:TRIG:SWE NORM")
    set_rf_input(scope, 1, 2)
    direction, = bus.master_read(("dio.dir",))
    if direction & 0xFF:
        raise RuntimeError("Master TTL2's 8-pin direction group must already be configured as output")
    bus.load(programs[MASTER_LINE_KEY])
    arm(scope, 1)
    bus.write([START])
    if not captured(scope, 1.2) or bus.status(0x59400)[0]:
        raise RuntimeError("Master TTL2 line check failed")
    digital_edge(*waveform(scope, 1))
    cds_dly, = bus.read(("cds.dly",), rwg=True)
    if cds_dly != 0x000B7D5C:
        raise RuntimeError(f"CDS.DLY differs from the 8.117 ns reference fixture: {cds_dly:#x}")
    run_shot(bus, programs["hw-scope-init", 0], 0x59000)
    calibration_muted(bus)
    monitor_registers = ("scp.tgm", "scp.cdm")
    saved = bus.read(monitor_registers, rwg=True)
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    rows = []
    try:
        with isolated_broadcast(bus):
            for i, (path, gap, nonce, master_key, rwg_key) in enumerate(cases):
                code = EPOCH_BASE + nonce
                retries = arm_calibration_shot(scope, bus, programs, master_key, rwg_key, code)
                master_exc, _, _ = bus.status(code)
                rwg_exc, _, (wake_exc, cod) = bus.status(code, rwg=True, extra=("$0d", "$0e"))
                if master_exc or rwg_exc or wake_exc or cod != code:
                    raise RuntimeError(f"invalid epoch on shot {i + 1}: "
                                       f"EXC={master_exc:#x}/{rwg_exc:#x}/{wake_exc:#x}, COD={cod:#x}")
                calibration_muted(bus)
                ft0, fte = bus.read(("ft0", "fte"), rwg=True)
                expected_ft0 = ((PHASE_MHZ if gap else 50) * (1 << 32) + 125) // 250
                if (ft0, fte) != (expected_ft0, 0x11000000):
                    raise RuntimeError(f"calibration carrier mismatch: FT0={ft0:#x}, FTE={fte:#x}")
                t, ttl = waveform(scope, 1)
                rf_t, rf = waveform(scope, 2)
                if t.shape != rf_t.shape or not np.allclose(t, rf_t, atol=1e-13, rtol=0):
                    raise RuntimeError("scope channels returned separate sampling grids")
                if args.output:
                    np.savez_compressed(args.output / f"{path}_{gap:02}_{i:04}.npz", t=t, ttl=ttl, rf=rf)
                row = {"path": path, "off_cycles": gap, "epoch_code": code, "trigger_retries": retries,
                       **calibration_edges(t, ttl, rf, gap)}
                rows.append(row)
                if args.output:
                    with (args.output / "records.jsonl").open("a") as checkpoint:
                        checkpoint.write(json.dumps(row, allow_nan=False) + "\n")
                if (i + 1) % 25 == 0:
                    print(json.dumps({"captured": i + 1, "total": len(cases)}), flush=True)
    finally:
        for name, value in zip(monitor_registers, saved, strict=True):
            bus.write(store(C_RWG, name, value), rwg=True)
        if bus.read(monitor_registers, rwg=True) != saved:
            raise RuntimeError("RWG SCP monitor restoration failed")
    result = {"command": args.command, "cds_dly": cds_dly, "shots_per_configuration": args.shots,
              "ap0": args.amp, "phase_reload": args.phase_reload, **calibration_summary(args.command, rows)}
    if args.output:
        (args.output / "summary.json").write_text(json.dumps({**result, "records": rows}, indent=2) + "\n")
    if args.command == "phase-continuity":
        print("Path  Off cycles  Mean (deg)  SD (deg)   Mean (ps)  Coherent")
        for row in result["comparison"]:
            sd = row["phase_sd_deg"]
            spread = f"{sd:8.3f}" if sd is not None else "     n/a"
            print(f"{row['path']:4}  {row['off_cycles']:10}  {row['phase_mean_deg']:10.3f}  {spread}"
                  f"  {row['phase_mean_ps']:10.1f}  {row['phase_coherent']}")
    print(json.dumps(result, allow_nan=False), flush=True)


def calibration_main(argv):
    parser = argparse.ArgumentParser(description="Chassis 2 common-epoch oscilloscope calibration")
    parser.add_argument("command", choices=CALIBRATION_COMMANDS)
    execution = parser.add_mutually_exclusive_group()
    execution.add_argument("--dry-run", action="store_true", help="validate images offline (default)")
    execution.add_argument("--live", action="store_true", help="transmit only after checking the bench wiring")
    parser.add_argument("--confirm-ch1-master-ttl2", action="store_true",
                        help="confirm CH1 Master 0 TTL2 at 1 MΩ and CH2 RWG 2 RF0 at 50 Ω")
    parser.add_argument("--phase-reload", action="store_true",
                        help="reload the cross-trig-skew RF0 rising strobe from POF=0")
    parser.add_argument("--shots", type=int, default=50, help="shots per configuration (default 50)")
    parser.add_argument("--amp", type=calibration_amplitude, default="0.10", help="fraction of full scale (max 0.15)")
    parser.add_argument("--output", type=Path, help="new directory for raw captures and summary.json")
    parser.add_argument("--compiler", type=Path, default=DEFAULT_EXE)
    args = parser.parse_args(argv)
    if args.live and not args.confirm_ch1_master_ttl2:
        parser.error("--live requires --confirm-ch1-master-ttl2 for CH1 Master 0 TTL2 and CH2 RWG 2 RF0")
    if args.live and args.output and args.output.exists():
        parser.error("choose a new --output directory to preserve earlier captures")
    try:
        first_nonce = secrets.randbelow(1024) if args.live else 0
        cases = calibration_requests(args.command, args.shots, args.amp, first_nonce,
                                     phase_reload=args.phase_reload)
    except ValueError as failure:
        parser.error(str(failure))
    requests = [CLEANUP_KEY, MASTER_LINE_KEY, ("hw-scope-init", 0)]
    requests.extend(key for _, _, _, *keys in cases for key in keys)
    programs = images(requests, args.compiler)
    validate_calibration_images(programs, cases, args.amp)
    if not args.live:
        frames = count_calibration_frames(programs)
        print(json.dumps({"dry_run": True, "command": args.command, "scope": SCOPE_IP,
                          "ch1": "Master 0 TTL2 at 1 MΩ", "ch2": "RWG 2 RF0 at 50 Ω",
                          "shots": len(cases), "images": len(programs), "download_frames": frames,
                          "ap0": args.amp, "phase_reload": args.phase_reload,
                          "frequency_mhz": PHASE_MHZ if args.command == "phase-continuity" else 50,
                          "off_cycles": PHASE_GAPS if args.command == "phase-continuity" else []}))
        return

    from oasm.rtmq2.intf import eth_intf

    intf = eth_intf("eno1", dst=CHASSIS_MAC)
    if intf.src.hex(":") != HOST_MAC:
        raise RuntimeError("unexpected host Ethernet MAC")
    with Vxi11(SCOPE_IP) as scope, intf:
        bus = Bus(intf, 0, 3, 0.5)
        # Identity must be established before sending even the cleanup image.
        validate_identity(bus, 2, programs[CLEANUP_KEY])
        try:
            measure_calibration(scope, bus, programs, cases, args)
        finally:
            try:
                bus.write(programs[CLEANUP_KEY], rwg=True)
                calibration_muted(bus)
                print(json.dumps({"rf_off_verified": True}), flush=True)
            finally:
                scope.write(":STOP")


def legacy_main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inspect", action="store_true")
    mode.add_argument("--execute", action="store_true")
    mode.add_argument("--dry-run", action="store_true")
    parser.add_argument("--map-only", action="store_true")
    parser.add_argument("--recheck-wiring", action="store_true", help="recheck the confirmed IO1/CH1 and RF0/CH2 mapping")
    parser.add_argument("--samples", type=int, default=50)
    parser.add_argument("--gap-repeats", type=int, default=3)
    parser.add_argument("--skip-gaps", action="store_true")
    parser.add_argument("--edge-phase", action="store_true")
    parser.add_argument("--cross-board", action="store_true",
                        help="use confirmed CH1 Master TTL, CH2 RWG RF0 wiring")
    parser.add_argument("--master-pin", type=int, default=0)
    parser.add_argument("--phase-repeats", type=int, default=10)
    parser.add_argument("--output", type=Path)

    parser.add_argument("--compiler", type=Path, default=DEFAULT_EXE)
    args = parser.parse_args()
    if not (1 <= args.samples <= 100 and 1 <= args.gap_repeats <= 10 and 1 <= args.phase_repeats <= 50):
        parser.error("require 1–100 edge samples, 1–10 gap repeats and 1–50 phase repeats")
    if args.inspect:
        with Vxi11(SCOPE_IP) as scope:
            print(json.dumps(inspect(scope), sort_keys=True))
        return
    if args.cross_board and (args.map_only or args.edge_phase or args.recheck_wiring):
        parser.error("cross-board mode has its own Master TTL wiring check")
    if not 0 <= args.master_pin < 32:
        parser.error("Master TTL pin must be 0–31")
    keys = [("hw-rwg-mute", 0), ("hw-scope-clean", 0), ("hw-scope-init", 0)]
    if args.cross_board:
        start = secrets.randbelow(1024) if args.execute else 0
        nonces = [(start + i) % 1024 for i in range(args.samples)]
        keys.append(("hw-scope-master-line", args.master_pin))
        keys.extend(("hw-scope-cross-master", args.master_pin * 1024 + nonce) for nonce in nonces)
        keys.extend(("hw-scope-cross-rwg", nonce) for nonce in nonces)
    else:
        keys.extend(("hw-scope-digital", 32 * pin + 64 * (pin + 1)) for pin in (0, 1))
    if args.edge_phase:
        keys.extend((f"hw-scope-{mode}", 32 * pin + residue)
                    for mode in EDGE_MODES for pin in (0, 1)
                    for residue in (range(5) if mode != "fall" else (0,)))
    elif not args.cross_board:
        keys.extend((mode, 32 * pin + gap)
                    for mode in ("hw-scope-rf", "hw-scope-guard")
                    for pin in (0, 1) for gap in (0, *range(6, 21)))
    requests = images(keys, args.compiler)
    if args.cross_board:
        validate_cross_images(requests, args.master_pin, nonces)
    elif args.edge_phase:
        validate_edge_images(requests)
    else:
        validate_images(requests)
    if not args.execute:
        print(json.dumps({"dry_run": True, "images": len(requests), "scope": SCOPE_IP}))
        return

    if args.output and args.output.exists():
        parser.error("choose a new --output directory to preserve the previous traces")

    from oasm.rtmq2.intf import eth_intf

    intf = eth_intf("eno1", dst=CHASSIS_MAC)
    if intf.src.hex(":") != HOST_MAC:
        raise RuntimeError("unexpected host Ethernet MAC")
    with Vxi11(SCOPE_IP) as scope, intf:
        state = inspect(scope)
        print(json.dumps(state, sort_keys=True), flush=True)
        enabled = [channel for channel, item in state["channels"].items() if item["display"] == "1"]
        if len(enabled) != 2:
            raise RuntimeError("enable exactly the two cabled channels on the scope")
        bus = Bus(intf, 0, 3, 0.5)
        validate_identity(bus, 2, requests[("hw-rwg-mute", 0)])
        try:
            if args.cross_board:
                measure_cross(scope, bus, requests, args.master_pin, nonces, args.output)
                return
            if args.recheck_wiring:
                if enabled != [1, 2]:
                    raise RuntimeError("the confirmed wiring requires CH1 and CH2")
                pin, io, rf = 1, 1, 2
                configure(scope, [io])
                arm(scope, io)
                run_shot(bus, requests[("hw-scope-digital", 160)], 0x59102)
                if not captured(scope, 1):
                    raise RuntimeError("confirmed IO1 wiring no longer triggers CH1")
                _, height = digital_edge(*waveform(scope, io))
                print(json.dumps({"pin": pin, "io_channel": io, "rf_channel": rf,
                                  "digital_height_v": height}), flush=True)
            else:
                pin, io, rf = mapping(scope, bus, requests, enabled)
            if not args.map_only:
                if args.edge_phase:
                    measure_edges(scope, bus, requests, pin, io, rf, args)
                else:
                    measure(scope, bus, requests, pin, io, rf, args)
        finally:
            bus.write(requests[("hw-scope-clean", 0)], rwg=True)
            check_muted(bus)
            amplitude, = bus.read(("ap0",), rwg=True)
            if amplitude & 0xFFFFF:
                raise RuntimeError(f"RF0 cleanup read back nonzero AP0: {amplitude:#x}")
            print(json.dumps({"rf_off_verified": True, "ap0": amplitude}), flush=True)
            scope.write(":STOP")


if __name__ == "__main__":
    if sys.argv[1:2] and sys.argv[1] in CALIBRATION_COMMANDS:
        calibration_main(sys.argv[1:])
    else:
        legacy_main()
