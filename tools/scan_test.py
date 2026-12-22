#!/usr/bin/env python3
"""Exercise the native compiler CLI and byte-locked calibration images."""

import argparse
from hashlib import sha256
import json
import struct
import subprocess
import tempfile
from pathlib import Path

from scan import DEFAULT_EXE, scan

# CHASSIS2_CALIBRATION §7. Hash the big-endian 32-bit words emitted by the CLI.
# All 24 probe mode names plus a second hw-smoke parameter.
PROBE_IMAGES = (
    ("hw-mot-preload", 0, 46, "f9ab3127648df00d5ee3daaee151d9cd1c4c60e2c0179f7f1933e989cebcefe3"),
    ("hw-mot-master", 102400, 243, "3d52593c1d0f2c1192348967491349d272a54a355694d8c3717d5e2c96c5b7ec"),
    ("hw-mot-rwg", 102400, 42, "4f5899d4a205d00172a4fe3e37a24a9e660142b884f6042070ef8fde5300a3f4"),
    ("hw-scope-init", 0, 288, "e5ff0ca415affa94da2f76df51166f97de847b2919f7eeafec8629d2dec16456"),
    ("hw-scope-clean", 0, 10, "447db7ce634250b1888940ae910b41842b5b30673b8889fd383b40bc67fcccf3"),
    ("hw-scope-master-line", 2, 56, "47464b2ad9669f95b2dff866dfdc1bc7c5c1f47e2f52dac2c9deb50c19ed067a"),
    ("hw-scope-cross-master", 2049, 193, "00ff2e1636b0b5c92640c1d9c01455b09eeb3a3b6da3573584d20c7d33e5df9a"),
    ("hw-scope-cross-rwg", 1, 166, "cda8412ae0423a5eccd6f02bfd99fd794f5cbd9fe11fb36ea4c5b3fcb7bace16"),
    ("hw-scope-digital", 0, 45, "cb6b3b07b2403dae03b4b1be481a6509e324d3f7ef5f29ea8c7c335ed6ba9f9a"),
    ("hw-scope-fall", 0, 180, "7d1150aed0f974470ad6af40c2c00e3902b8e41287337d71f489755980785fbd"),
    ("hw-scope-phase-reset", 0, 202, "87a1f8f5b64515029adc4ff81fdd85025c8043b73deefe6835cf1e5211a55720"),
    ("hw-scope-phase-sbg", 0, 202, "39a434f61ed7c6a9927453280b3dd88c5c057b6658a3b44b0d4a5fd016d5c5d0"),
    ("hw-scope-phase-pdm", 0, 191, "e5069a7a9de5422e30c6fa02832e4f1037d82ee9c2706ae17852ea8a4d2ea649"),
    ("hw-scope-rf", 14, 179, "9ed2ca7910e161ce8dbc63fb4cfbd0c8d02504a9e25a74eab48cca5fab0c31ef"),
    ("hw-scope-guard", 14, 189, "9b9a6d7581a162d4ba27cd21695f845136681c3ba9184cec3c8d5f4ffc287d89"),
    ("hw-smoke", 5, 23, "f154b18736edfb52b4c41d41eb836b714b930465f426b14dcfb5a27e59df34b7"),
    ("hw-cliff-rwg", 55296, 79, "329a37709f9beacde3bfe03ee4855732861ad46c9b81a17806ec4a250731f0ff"),
    ("hw-cliff-master", 3072, 93, "6d5f336bc6af7cdc9c2310e5e1f113a49f62f26dafe7ffbef5196a65abe6cd3f"),
    ("hw-inshot-rwg", 46080, 83, "e81127fe15d80bfbcd5938a394c5cdce0ffe5e651b2140e653f0545aef78ae11"),
    ("hw-inshot-master", 3072, 305, "ee749554626f39feb56408865698f6d2b9c7d0483756a0fb7fabd8412ee75f72"),
    ("hw-link-master", 6144, 254, "48c241d8defe850a17c2f915e5ac6657472f9bbafd64c2f84b2136165e3edbcd"),
    ("hw-link-rwg", 0, 36, "8a06ac56bfeaab9fc10946e2eeefd5b59d1854b142c7c402fac68380f0bad941"),
    ("hw-rwg-mute", 0, 5, "c060980d5804a0e5c6ae4e2aec58396900842d277be56627fcf209698298b2f2"),
    ("hw-rwg-check", 0, 27, "1758a355c0b8ea008ed198e412257d0f534a2317bf1fb504b17f5d553ce6b7dd"),
    ("hw-smoke", 1, 23, "2ede0533ae80f059c47d016906f4a8b28bafe0e6acb717053d7ea89b0c232f09"),
)

def check_probes(binary):
    requests = [(mode, arg) for mode, arg, _, _ in PROBE_IMAGES]
    for row, (mode, arg, count, digest) in zip(scan(requests, binary), PROBE_IMAGES, strict=True):
        assert "words" in row, (mode, arg, row)
        assert len(row["words"]) == count, (mode, arg, len(row["words"]), count)
        payload = struct.pack(f">{count}I", *row["words"])
        assert sha256(payload).hexdigest() == digest, (mode, arg)
    print(f"{len(PROBE_IMAGES)} hw-* images match the byte-exact baseline", flush=True)


def check_calibration_probes(binary):
    flag = 1 << 40
    packed = flag + (78643 << 15) + 1
    edges = ("hw-scope-cross-master", "hw-scope-cross-rwg", "hw-scope-fall-skew")
    phase = ("hw-scope-phase-sbg", "hw-scope-phase-pdm")
    requests = [(mode, packed) for mode in edges]
    requests += [(mode, packed + (gap << 10)) for mode in phase for gap in (17, 18, 19, 21, 22, 23)]
    reload_mode = "hw-scope-cross-rwg-reload"
    requests += [(reload_mode, packed), ("hw-scope-clean", flag)]
    rows = scan(requests, binary)
    for request, row in zip(requests, rows, strict=True):
        assert row.get("words"), (request, row)
    assert rows[1] == rows[2]  # Both edge measurements use the same RF pulse.
    assert [word for word in rows[0]["words"] if word >> 24 == 0x18] == [
        0x18D01100, 0x18D01111, 0x18D01100,
    ]
    ft0 = ((53 * (1 << 32)) + 125) // 250
    for row in rows[3:-2]:
        assert [word for word in row["words"] if word >> 24 == 0x26] == [
            0x26800000 | (ft0 >> 20), 0x26900000 | (ft0 & 0xFFFFF),
        ]
    reload_words = rows[-2]["words"]
    assert [word for word in reload_words if word >> 24 == 0x25] == [
        0x25880000, 0x25800110, 0x25900010, 0x25800110, 0x25900000,
    ]
    assert [word for word in reload_words if word >> 24 == 0x24] == [0x24900000]
    assert [word for word in reload_words if word >> 24 == 0x26] == [
        word for word in rows[1]["words"] if word >> 24 == 0x26
    ]
    bad_amp = [(mode, flag + (amp << 15)) for mode in (edges[1], reload_mode) for amp in (0, 78644)]
    assert all("0.15 FS" in row["error"] for row in scan(bad_amp, binary))
    bad_gaps = [(mode, packed + (gap << 10)) for mode in phase for gap in (16, 20, 24)]
    assert all("17–23" in row["error"] for row in scan(bad_gaps, binary))
    print("Common-epoch TTL2/RF0 images, rising-edge reload, both 53 MHz phase paths and input guards passed",
          flush=True)


ROUTE = dict(dst=0xFFFF, tag=7, receiverLag=0, senderLead=0, transit=20, release=0)


def check_closed_loop(binary, tmp):
    def route_file(name, **overrides):
        path = tmp / f"{name}.json"
        path.write_text(json.dumps({**ROUTE, **overrides}), encoding="utf-8")
        return path

    route = route_file("route with spaces")
    cutoff = route_file("at-cutoff", receiverLag=25, transit=21)
    early = route_file("early", receiverLag=7, transit=1)
    noncausal = route_file("noncausal", transit=0)
    over = route_file("past-cutoff", receiverLag=26)
    long = route_file("long", transit=1 << 64)
    total = route_file("long-shot", transit=1 << 31)
    absent = tmp / "no-such-route.json"
    commands = [
        "closed-loop 48",
        "closed-loop 47",
        "closed-loop 100001",
        *(f"closed-loop {width} --route {route}" for width in (48, 100_000)),
        f"closed-loop 48 --route {cutoff}",
        *(f"closed-loop 48 --route {path}" for path in (early, noncausal, over, long, total, absent)),
    ]
    result = subprocess.run([binary, "batch"], input="\n".join(commands) + "\n",
                            capture_output=True, text=True, check=True)
    missing, low, high, first, last, at_cutoff, *failures = map(json.loads, result.stdout.splitlines())
    messages = ("missing route", "outsideDomain", "outsideDomain", "earlyWake", "noncausal",
                "arming cutoff", "clockRange", "clockRange", "no-such-route.json")
    for row, message in zip((missing, low, high, *failures), messages, strict=True):
        assert message in row["error"], (message, row)
    assert last["maxCycles"] - first["maxCycles"] == 2 * (100_000 - 48)
    assert at_cutoff["maxCycles"] > first["maxCycles"]
    back_edges_at = []
    for row in (first, last):
        assert [(b["boardId"], b["kind"]) for b in row["boards"]] == [(0, "master"), (1, "rwg")]
        back_edges = []
        for board in row["boards"]:
            words = board["words"]
            assert 0 < len(words) <= 131072
            # Retry setup holds the literal attempt cap in $1F. The signed
            # PTR offset is relative to the issuing instruction's PC.
            head = words.index(0x1F200002) + 3
            edges = [(pc, pc + (word & 0xFF) - 256) for pc, word in enumerate(words)
                     if word >> 16 == 0x00F3 and word & 0x80]
            assert len(edges) == 1 and edges[0][1] == head, (board["boardId"], edges)
            back_edges.extend(edges)
        back_edges_at.append(back_edges)
    assert back_edges_at[0] == back_edges_at[1]
    master, rwg = (b["words"] for b in first["boards"])
    assert 0x02900080 in master
    # Two calls target the same helper entry. Its single-word return resides
    # in the function library after the terminal hold.
    calls = [(pc, word & 0xFFFFF) for pc, word in enumerate(master) if word >> 20 == 0xB]
    assert len(calls) == 3 and calls[0][1] == calls[1][1] != calls[2][1], calls
    assert calls[0][1] > calls[2][0]
    # One SBG commit applies the staged tone and paired output.
    assert [w for w in rwg if w >> 24 == 0x21] == [0x21D70606]
    assert rwg.count(0x06210001) == 1 and 0x07210001 not in rwg
    direct = subprocess.check_output([binary, "closed-loop", "48", "--route", route], text=True)
    assert json.loads(direct) == first
    print("Closed-loop domain, route limits, call deduplication, co-commit and retry PC passed", flush=True)

def check_artifact_export(binary, tmp):
    route = tmp / "export-route.json"
    route.write_text(json.dumps(ROUTE), encoding="utf-8")
    closed_loop = json.loads(subprocess.check_output(
        [binary, "closed-loop", "48", "--route", route], text=True
    ))
    for mode, link in (("artifact", "rtlink"), ("artifact-ttl", "ttlTrigger")):
        dest = tmp / mode
        output = subprocess.check_output([binary, mode, "48", dest], text=True)
        manifest = json.loads((dest / "manifest.json").read_text(encoding="utf-8"))
        assert manifest == json.loads(output)
        assert {k: manifest[k] for k in ("param", "masterBoard", "destination", "tag", "pulsePin")} == {
            "param": 48, "masterBoard": 0, "destination": ROUTE["dst"], "tag": ROUTE["tag"], "pulsePin": 16,
        }
        kinds = ["master", "rwg" if link == "rtlink" else "master"]
        assert [(row["boardId"], row["kind"]) for row in manifest["boards"]] == list(enumerate(kinds))
        for row in manifest["boards"]:
            board, kind = row["boardId"], row["kind"]
            assert row["binFile"] == f"board_{board}_{kind}.bin"
            data = (dest / row["binFile"]).read_bytes()
            assert len(data) == row["wordCount"] * 4
            assert sha256(data).hexdigest() == row["sha256"]
            words = struct.unpack(f">{row['wordCount']}I", data)
            assert words[:2] == (0x1D200000, 0x02900004)
            sync = row["sync"]
            if link == "rtlink":
                assert list(words) == closed_loop["boards"][board]["words"]
            if board == 0:
                assert sync == {"link": "master"}
            else:
                assert sync["link"] == link
                assert sync["transit"] == 20 and sync["release"] == 0
                if link == "rtlink":
                    assert (sync["initialBudget"], sync["steadyBudget"]) == (38, 29)
                    assert (sync["destination"], sync["tag"]) == (ROUTE["dst"], ROUTE["tag"])
                else:
                    assert (sync["pulsePin"], sync["rsm"], sync["triggerSource"]) == (16, 128, "gpio")
                    assert words.count(0x02900080) == 2
    print("RTLink and TTL artifact manifests, hashes and big-endian images passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=DEFAULT_EXE)
    binary = parser.parse_args().binary.resolve()
    check_probes(binary)
    check_calibration_probes(binary)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        check_closed_loop(binary, root)
        check_artifact_export(binary, root)


if __name__ == "__main__":
    main()
