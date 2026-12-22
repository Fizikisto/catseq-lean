"""Call the native RTMQ batch compiler without a Lean installation."""

import json
import os
from pathlib import Path
import subprocess

DEFAULT_EXE = Path(__file__).resolve().parents[1] / ".lake/build/bin/rtmqPulse"


def scan(requests, executable=DEFAULT_EXE):
    """Return a single-board image, a multi-board image, or a diagnostic per point."""
    result = subprocess.run(
        [str(Path(executable).resolve()), "batch"],
        input="".join(f"{template} {time}\n" for template, time in requests),
        capture_output=True,
        text=True,
        check=True,
        # Keep the platform loader environment, with no Lean tools on PATH.
        env={**os.environ, "PATH": os.defpath},
    )
    responses = [json.loads(line) for line in result.stdout.splitlines()]
    if len(responses) != len(requests):
        raise RuntimeError(f"compiler returned {len(responses)} rows for {len(requests)} requests")
    return responses
