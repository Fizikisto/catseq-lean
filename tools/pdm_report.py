"""Recompute PDM measurements from a completed hw_pdm run. No device access."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
from statistics import mean, stdev

import numpy as np
from scipy.signal import hilbert


def intervals(ns, env, level):
    """Half-amplitude crossings with linear interpolation."""
    indices, = np.where(np.diff(env > level))
    if env[0] >= level or env[-1] >= level:
        raise ValueError("truncated pulse")
    edges = ns[indices].astype(float)
    edges += (level - env[indices]) * np.diff(ns)[indices] / np.diff(env)[indices]
    return list(zip(edges[::2], edges[1::2], strict=True))


def measure(root, row, image, level):
    path = root / row["file"]
    with np.load(path) as a:
        t, v = a["t"], a["rf"]
    ns = (t - row["marker"]) * 1e9
    env = np.abs(hilbert(v - np.mean(v[ns < -180])))
    issues = image["pdm"][1:-1]
    width, gap = image["width"], image["gap"]
    starts = [issues[0][0]]
    if gap:
        starts.append(issues[2][0])
    cycles = [(s - image["marker"]) * 4 for s in starts]
    # Split widely separated pulses halfway between the nominal fall and rise,
    # allowing for the approximately -50 ns RF-to-marker skew. Never split short gaps.
    split = (cycles[0] + 4*width + cycles[-1]) / 2 - 50
    for i, (start, requested) in enumerate(zip(starts, cycles, strict=True)):
        if gap <= 12 and i:
            break
        mask = (ns < split if i == 0 else ns >= split) if gap > 12 else slice(None)
        e = env[mask]
        high = intervals(ns[mask], e, level)
        low = [(a[1], b[0]) for a, b in zip(high, high[1:])]
        is_gap = 0 < gap <= 12
        windows = low if is_gap else high
        longest = max(windows, key=lambda w: w[1]-w[0], default=None)
        length = longest[1]-longest[0] if longest else 0.
        tap = (row["cds_dly"] >> 16) & 15
        yield dict(file=row["file"], case=row["name"], rep=row["rep"], tap=tap,
                   pulse=i, width=width, gap=gap, start=start, parity=(start+tap) % 2,
                   level_v=level, peak_v=float(e.max()), regions=len(high),
                   length_ns=length, detected=int(length >= 4),
                   rise_ns=longest[0]-requested if longest and not is_gap else None,
                   fall_ns=longest[1]-requested-4*width if longest and not is_gap else None)


def report(folder):
    config = json.loads((folder / "plan.json").read_text())
    root = folder / "capture"
    shutdown = json.loads((root / "shutdown.json").read_text())
    if shutdown != dict(cds_dly="0xb7d5c", pdm="0x1111", dds="0x0", ap0="0x0"):
        raise ValueError("missing restoration or mute")
    rows = [json.loads(line) for line in (root / "records.jsonl").read_text().splitlines()]
    jobs = [(group, name) for group in config["groups"] for name in group["order"]]
    plateau = []
    for row, (group, name) in zip(rows, jobs, strict=True):
        image = config["cases"][name]
        data = b"".join(w.to_bytes(4, "big") for w in image["words"])
        expected_file = f"{name}-t{group['tap']}-r{group['rep']}.npz"
        if (row["file"] != expected_file or row["name"] != name or row["rep"] != group["rep"]
                or row["cds_dly"] != config["delays"][str(group["tap"])]["value"]
                or row["sha256"] != image["sha256"] or row["sha256"] != sha256(data).hexdigest()):
            raise ValueError(f"capture mismatch at {row['file']}")
        if image["width"] == 64:
            with np.load(root / row["file"]) as a:
                t = a["t"] - row["marker"]
                samples = a["rf"][(t > 40e-9) & (t < 150e-9)]
                plateau.append(float(np.sqrt(2) * samples.std()))
    level = mean(plateau)/2
    pulses = [pulse for r in rows for pulse in measure(root, r, config["cases"][r["name"]], level)]
    with (folder / "edges.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=pulses[0].keys())
        writer.writeheader()
        writer.writerows(pulses)
    print(f"{len(rows)} shots, half amplitude {level*1000:.3f} mV")
    if all(x["gap"] > 12 for x in pulses):
        compare_pairs(pulses)
        return
    for case in config["cases"]:
        group = [p for p in pulses if p["case"] == case]
        lengths = [x["length_ns"] for x in group if x["detected"]]
        print(f"{case} {len(lengths)}/{len(group)} {spread(lengths)}")


def spread(values):
    if not values:
        return "n/a"
    if len(values) == 1:
        return f"{values[0]:.3f} ns"
    return f"{mean(values):.3f} ± {stdev(values):.3f} ns"


def compare_pairs(pulses):
    for tap in sorted({x["tap"] for x in pulses}):
        long = [x for x in pulses if x["tap"] == tap and x["width"] >= 63]
        print(f"tap {tap}: rise {spread([x['rise_ns'] for x in long])}, "
              f"fall {spread([x['fall_ns'] for x in long])}")
    for width in sorted({x["width"] for x in pulses}):
        series = [x for x in pulses if x["width"] == width]
        for parity in (0, 1):
            group = [x for x in series if x["parity"] == parity]
            lengths = [x["length_ns"] for x in group if x["detected"]]
            print(f"width {width:2}, parity {parity}: {len(lengths)}/{len(group)} {spread(lengths)}")
        if width < 63:
            continue
        odd, even = [], []
        for a, b in zip(series[::2], series[1::2], strict=True):
            if a["file"] != b["file"] or not (a["detected"] and b["detected"]):
                raise ValueError("expected two measurable pulses in the same capture")
            diff = b["length_ns"] - a["length_ns"]
            if a["parity"] == b["parity"]:
                even.append(diff)
            else:
                odd.append(diff if b["parity"] else -diff)
        print(f"  105 cycles (odd minus even) {spread(odd)}, 110 (second minus first) {spread(even)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    report(parser.parse_args().folder)
