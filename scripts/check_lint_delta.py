"""Reject any new Lake linter error relative to the immutable proof baseline."""

import re
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def diagnostics(log: str) -> list[str]:
    rule = ""
    found = []
    for line in log.splitlines():
        if m := re.match(r"/- The " + chr(96) + r"(\w+)" + chr(96) + " linter reports:", line):
            rule = m[1]
        if "error:" in line or line.startswith("#check "):
            match = re.search(r"(?:error: |#check )@?(Uniform\S+) (.*)", line)
            if not rule or not match:
                raise ValueError(line)
            found.append(f"{rule} {match[1]} {match[2]}")
    count = re.search(r"Found (\d+) errors?", log)
    if not count or len(found) != int(count[1]):
        raise ValueError("unrecognized Lake linter report")
    return sorted(found)


def main() -> None:
    run = subprocess.run(
        ["lake", "lint"],
        cwd=ROOT / "lean",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf8",
        timeout=600,
    )
    if run.returncode == 0:
        return
    print(run.stdout)
    if run.returncode != 1:
        raise SystemExit(run.returncode)
    found = diagnostics(run.stdout)
    baseline = Path(__file__).with_name("lake-lint-baseline.txt").read_text("utf8").splitlines()
    added = Counter(found) - Counter(baseline)
    if added:
        raise SystemExit(f"new Lean linter findings {added}")
    print(f"::warning::{len(found)} existing Lean lint findings, zero new findings")


if __name__ == "__main__":
    main()
