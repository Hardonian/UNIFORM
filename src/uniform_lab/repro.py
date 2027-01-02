"""Cross-platform reproducibility runner for UNIFORM verification gates."""

from __future__ import annotations

import shutil
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .cert_ops import find_repo_root


@dataclass(frozen=True)
class GateStepResult:
    name: str
    command: tuple[str, ...]
    ok: bool
    returncode: int
    duration_seconds: float
    skipped: bool = False
    detail: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "command": list(self.command),
            "ok": self.ok,
            "returncode": self.returncode,
            "duration_seconds": round(self.duration_seconds, 3),
            "skipped": self.skipped,
            "detail": self.detail,
        }


def _run_step(name: str, command: list[str], *, cwd: Path) -> GateStepResult:
    t0 = time.monotonic()
    proc = subprocess.run(
        command,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    dt = time.monotonic() - t0
    combined = (proc.stdout + "\n" + proc.stderr).strip()
    tail = "\n".join(combined.splitlines()[-(8 if proc.returncode == 0 else 160) :])
    return GateStepResult(
        name=name,
        command=tuple(command),
        ok=proc.returncode == 0,
        returncode=proc.returncode,
        duration_seconds=dt,
        skipped=False,
        detail=tail,
    )


def run_repro(
    *,
    repo_root: Path | None = None,
    skip_lean: bool = False,
    skip_rust: bool = False,
    skip_pytest: bool = False,
) -> dict[str, Any]:
    """Execute the full cross-platform UNIFORM verification gates (Windows/Linux/macOS)."""
    root = find_repo_root(repo_root)
    py = sys.executable
    steps: list[GateStepResult] = []

    bench_script = root / "scripts" / "run_benchmarks.py"
    if bench_script.exists():
        steps.append(_run_step("benchmarks", [py, str(bench_script)], cwd=root))

    bundle_script = root / "scripts" / "build_cert_bundle.py"
    if bundle_script.exists():
        steps.append(_run_step("cert_bundle", [py, str(bundle_script), "--check"], cwd=root))

    if not skip_pytest:
        steps.append(_run_step("pytest", [py, "-m", "pytest", "-q"], cwd=root))
    else:
        steps.append(GateStepResult("pytest", (), True, 0, 0, skipped=True, detail="skipped"))

    if not skip_rust:
        cargo = shutil.which("cargo")
        manifest = root / "rust-scanner" / "Cargo.toml"
        if cargo is not None and manifest.exists():
            steps.append(
                _run_step(
                    "rust_cargo_test",
                    [cargo, "test", "--manifest-path", str(manifest), "--release"],
                    cwd=root,
                )
            )
        else:
            steps.append(
                GateStepResult(
                    "rust_cargo_test",
                    (),
                    False,
                    127,
                    0,
                    skipped=True,
                    detail="cargo or manifest unavailable",
                )
            )
    else:
        steps.append(
            GateStepResult("rust_cargo_test", (), True, 0, 0, skipped=True, detail="skipped")
        )

    if not skip_lean:
        lake = shutil.which("lake")
        if lake is None:
            for cand in (
                Path.home() / ".elan" / "bin" / "lake.exe",
                Path.home() / ".elan" / "bin" / "lake",
            ):
                if cand.exists():
                    lake = str(cand)
                    break
        lean_dir = root / "lean"
        if lake is not None and lean_dir.is_dir():
            steps.append(
                _run_step("lean_build", [lake, "build", "Uniform", "UniformTest"], cwd=lean_dir)
            )
            lock_script = root / "scripts" / "check_statement_lock.py"
            if lock_script.exists():
                steps.append(_run_step("statement_lock", [py, str(lock_script)], cwd=root))
            axiom_script = root / "scripts" / "check_lean_axioms.py"
            if axiom_script.exists():
                steps.append(_run_step("lean_axioms", [py, str(axiom_script), "--json"], cwd=root))
        else:
            steps.append(
                GateStepResult(
                    "lean_build",
                    (),
                    False,
                    127,
                    0,
                    skipped=True,
                    detail="lake or lean/ unavailable",
                )
            )
    else:
        steps.append(GateStepResult("lean_build", (), True, 0, 0, skipped=True, detail="skipped"))

    for script in ("check_hygiene", "check_no_float_in_exact", "check_trust_boundary"):
        steps.append(_run_step(script, [py, f"scripts/{script}.py"], cwd=root))
    if not skip_rust and cargo and manifest.exists():
        steps.append(
            _run_step("clippy", [cargo, "clippy", "--", "-D", "warnings"], cwd=manifest.parent)
        )
    all_ok = all(s.ok for s in steps)
    return {
        "schema": "uniform.repro-report/v1",
        "ok": all_ok,
        "repo_root": str(root),
        "steps": [s.to_dict() for s in steps],
    }
