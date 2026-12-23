#!/usr/bin/env python3
"""Quick secret scan for UNIFORM.

Uses ``gitleaks`` when installed; otherwise falls back to deterministic regex
patterns for common credential formats and private keys.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {
    ".git",
    ".venv",
    ".lake",
    ".mypy_cache",
    ".ruff_cache",
    ".pytest_cache",
    "__pycache__",
    "dist",
    "node_modules",
    "target",
}
PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("github-token", re.compile(r"\bgh[pousr]_[A-Za-z0-9]{36,255}\b")),
    ("aws-access-key", re.compile(r"\bAKIA[0-9A-Z]{16}\b")),
    ("private-key-block", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
    ("stripe-live-secret", re.compile(r"\bsk_live_[0-9A-Za-z]{20,}\b")),
    ("slack-token", re.compile(r"\bxox[baprs]-[0-9A-Za-z-]{10,}\b")),
    ("google-api-key", re.compile(r"\bAIza[0-9A-Za-z_-]{35}\b")),
    ("gitlab-token", re.compile(r"\bglpat-[0-9A-Za-z_-]{20,}\b")),
    ("npm-token", re.compile(r"\bnpm_[A-Za-z0-9]{36}\b")),
)
MAX_SCAN_BYTES = 2_000_000


def iter_repo_files(root: Path) -> Iterator[Path]:
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(
            name
            for name in dirnames
            if name not in SKIP_DIRS and not name.endswith(".egg-info")
        )
        for filename in sorted(filenames):
            yield Path(dirpath) / filename


def scan_text(text: str, *, path: str = "<text>") -> list[dict[str, Any]]:
    findings: list[dict[str, Any]] = []
    for label, pattern in PATTERNS:
        for match in pattern.finditer(text):
            line = text.count("\n", 0, match.start()) + 1
            findings.append({"pattern": label, "path": path, "line": line})
    return findings


def regex_scan(root: Path) -> dict[str, Any]:
    findings: list[dict[str, Any]] = []
    scanned = 0
    for path in iter_repo_files(root):
        try:
            if path.is_symlink() or path.stat().st_size > MAX_SCAN_BYTES:
                continue
            raw = path.read_bytes()
        except OSError:
            continue
        if b"\x00" in raw[:4096]:
            continue
        text = raw.decode("utf-8", errors="ignore")
        scanned += 1
        findings.extend(scan_text(text, path=str(path.relative_to(root))))
    return {
        "backend": "regex-fallback",
        "scanned_files": scanned,
        "findings": findings,
        "ok": not findings,
    }


def gitleaks_scan(root: Path, *, timeout: float = 120.0) -> dict[str, Any]:
    executable = shutil.which("gitleaks")
    if executable is None:
        return regex_scan(root)
    try:
        completed = subprocess.run(
            [
                executable,
                "detect",
                "--no-git",
                "--source",
                str(root),
                "--redact",
                "--exit-code",
                "1",
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        result = regex_scan(root)
        result["gitleaks_error"] = str(exc)
        return result
    return {
        "backend": "gitleaks",
        "returncode": completed.returncode,
        "findings": [],
        "ok": completed.returncode == 0,
        "stdout": completed.stdout.splitlines()[-20:],
        "stderr": completed.stderr.splitlines()[-20:],
    }


def run_secret_scan(root: Path = REPO_ROOT, *, backend: str = "regex") -> dict[str, Any]:
    if backend == "regex":
        return regex_scan(root)
    if backend == "gitleaks":
        if shutil.which("gitleaks") is None:
            return {"backend": "gitleaks", "ok": False, "error": "gitleaks not installed",
                    "findings": []}
        return gitleaks_scan(root)
    return regex_scan(root)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPO_ROOT)
    parser.add_argument("--json", dest="json_output", action="store_true")
    parser.add_argument("--backend", choices=("auto", "gitleaks", "regex"), default="regex")
    args = parser.parse_args(argv)
    result = run_secret_scan(args.root, backend=args.backend)
    if args.json_output:
        printable = {key: value for key, value in result.items() if key not in {"stdout", "stderr"}}
        print(json.dumps(printable, indent=2, sort_keys=True))
    elif result["ok"]:
        print(f"PASS: secret scan clean ({result['backend']})")
    else:
        print(f"FAIL: secret scan ({result['backend']}) found issues", file=sys.stderr)
        for finding in result.get("findings", []):
            print(
                f"  {finding.get('pattern')}: {finding.get('path')}:{finding.get('line')}",
                file=sys.stderr,
            )
        if result.get("error"):
            print("secret scan backend error (details redacted)", file=sys.stderr)
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
