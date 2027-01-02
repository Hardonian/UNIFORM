"""Compare published claims to live certificate replay and optional kernel evidence."""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from scripts import build_cert_bundle as bundle  # noqa: E402
from scripts.run_benchmarks import run_benchmarks  # noqa: E402
from tools.uniform_cert import verify_certificate_file  # noqa: E402


def normalized(s: str) -> str:
    return s.removeprefix("v").replace("-rc", "rc")


def audit(axiom_json: Path | None = None) -> dict[str, Any]:
    findings = []

    def check(name: str, observed: Any, expected: Any) -> None:
        if observed != expected:
            findings.append({"field": name, "observed": observed, "expected": expected})

    def read(name: str) -> str:
        return (ROOT / name).read_text(encoding="utf-8")

    score = json.loads(read("docs/RELEASE_SCORECARD.json"))
    manifest = json.loads(read("benchmarks/manifest.json"))
    readme = read("README.md")
    citation = read("CITATION.cff")
    package = read("src/uniform_lab/__init__.py")
    version = score["release_version"]
    versions = {
        "VERSION": read("VERSION").strip() if (ROOT / "VERSION").is_file() else "",
        "CITATION.cff": next(iter(re.findall(r'(?m)^version:\s*"?([^"\s]+)', citation)), ""),
        ".zenodo.json": json.loads(read(".zenodo.json")).get("version", ""),
        "pyproject.toml": tomllib.loads(read("pyproject.toml"))["project"]["version"],
        "__version__": next(iter(re.findall(r'__version__ = "([^"]+)"', package)), ""),
        "bundle": bundle.RELEASE_VERSION,
    }
    tags = [
        *re.findall(r"Release Notes \(`(v[\d.rc-]+)", readme),
        *re.findall(r"`([\d.rc-]+)` is the API-stabilization release candidate", readme),
    ]
    if not tags:
        tags = re.findall(r"\bv?\d+\.\d+\.\d+-?rc\d+\b", readme)
    if not tags:
        check("README release", None, version)
    for i, tag in enumerate(dict.fromkeys(tags)):
        versions[f"README release {i + 1}"] = tag
    for key, v in versions.items():
        if not v or normalized(v) != normalized(version):
            check(key, v or None, version)
    for name, doc in [("scorecard", score), ("manifest", manifest)]:
        check(name + ".lean_toolchain", doc.get("lean_toolchain"), bundle.LEAN_TOOLCHAIN)
    check("lean-toolchain", bundle.LEAN_TOOLCHAIN, "leanprover/lean4:v4.36.0")
    bench = run_benchmarks()
    check("benchmark replay failures", [r["id"] for r in bench["entries"] if not r["ok"]], [])
    for field in ("passed", "failed", "total"):
        check("benchmarks." + field, score["benchmarks"].get(field), bench[field])
    for field in ("lean_status", "oracle_status"):
        live = Counter(r[field] for r in bench["entries"])
        for status in ("PROPOSED", "LEAN_VERIFIED", "ORACLE_VERIFIED"):
            check(
                f"benchmarks.{field}.{status}",
                score["benchmarks"]["by_" + field].get(status),
                live[status],
            )
    counts: Counter[str] = Counter()
    certs = sorted((ROOT / "certificates").glob("*.cert.json"))
    passed = True
    for p in certs:
        res = verify_certificate_file(p)
        if not res.ok:
            passed = False
            check(p.name, res.errors, ())
        counts[json.loads(p.read_bytes())["provenance"]["verification_status"]] += 1
    check("certificates.total", score["certificates"]["total"], len(certs))
    check("all_oracle_verified", score["certificates"]["all_oracle_verified"], passed)
    for status, count in score["certificates"]["by_provenance"].items():
        check("certificates." + status, count, counts[status])
    check("theorem_receipts", score.get("theorem_receipts"), bundle.verify_theorem_receipts(ROOT))
    files = bundle._bundle_files()
    check("sha256sums_entries", score["sha256sums_entries"], len(files))
    current = set(read("SHA256SUMS").splitlines())
    fresh = set(bundle._render_sha256sums(files).splitlines())
    check("SHA256SUMS changed paths", sorted({line[66:] for line in current ^ fresh}), [])
    gate = score["axiom_gate"]
    if axiom_json is not None:
        if not axiom_json.is_file():
            raise ValueError("missing axiom report")
        live_gate = bundle._load_or_run_axiom_gate(axiom_json=axiom_json, run_lean_audit=False)
        check("kernel evidence", live_gate["status"], "PASS")
        for name, value in live_gate.items():
            check("axiom_gate." + name, gate.get(name), value)
        gate = live_gate
    for source, text in [("README", readme), ("CITATION", citation)]:
        for label, key in [
            ("audited modules", "modules_audited"),
            ("kernel theorems", "theorem_count"),
            ("definitions", "definition_count"),
        ]:
            for n in re.findall(r"([\d,]+)\s+" + label, text.replace("**", "")):
                check(source + " " + label, int(n.replace(",", "")), gate.get(key))
    return {
        "ok": not findings,
        "findings": findings,
        "benchmarks_passed": bench["passed"],
        "certificates": len(certs),
        "kernel_evidence": "supplied" if axiom_json else "scorecard only",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axiom-json", type=Path)
    out = audit(parser.parse_args().axiom_json)
    print(json.dumps(out, indent=2))
    raise SystemExit(int(not out["ok"]))
