"""Check tracked release inputs on disk, independently of Git normalization."""

import re
import subprocess
from pathlib import Path

tokens = re.compile(
    rb"\b(?:sorry|sorryAx|admit|native_decide|Lean\.ofReduceBool|implemented_by|unsafe)\b"
)
files = (
    subprocess.check_output(
        [
            "git",
            "ls-files",
            "-z",
            "scripts",
            "schemas",
            ".github/workflows",
            "*SHA256SUMS",
            "*.lean",
        ]
    )
    .decode()
    .split("\0")
)
bad = []
for name in filter(None, files):
    data = Path(name).read_bytes()
    if tokens.search(data) if name.endswith(".lean") else b"\r" in data:
        bad.append(name)
print("Hygiene violations", bad)
raise SystemExit(bool(bad))
