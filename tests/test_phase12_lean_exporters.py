"""Phase 12.6 tests: semantic Lean 4 Farkas and Sturm exporters with live Lean kernel checks."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from uniform_lab.cli import main
from uniform_lab.lean_exporter import export_farkas_lean, export_sturm_lean
from uniform_lab.proofs import FarkasCertificate

ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"


def _find_lake() -> str | None:
    direct = shutil.which("lake")
    if direct:
        return direct
    for candidate in (
        Path.home() / ".elan" / "bin" / "lake.exe",
        Path.home() / ".elan" / "bin" / "lake",
    ):
        if candidate.is_file():
            return str(candidate)
    return None


def test_export_farkas_lean_rejects_invalid_and_emits_semantic_proof() -> None:
    # Infeasible system: x_0 + x_1 <= -1 and -x_0 - x_1 <= -1 with lambda = [1, 1]
    cert = FarkasCertificate(
        matrix=((Fraction(1), Fraction(1)), (Fraction(-1), Fraction(-1))),
        bounds=(Fraction(-1), Fraction(-1)),
        multipliers=(Fraction(1), Fraction(1)),
    )
    lean_src = export_farkas_lean(cert, module_name="Uniform.TempTest.FarkasDemo")
    assert "theorem infeasible :" in lean_src
    assert "¬ ∃ x : Fin cols → ℚ" in lean_src
    assert "sorry" not in lean_src

    bad = FarkasCertificate(
        matrix=((Fraction(1),),),
        bounds=(Fraction(1),),
        multipliers=(Fraction(1),),
    )
    with pytest.raises(ValueError, match="invalid Farkas certificate"):
        export_farkas_lean(bad)


def test_export_sturm_lean_emits_soundness_backed_theorem_and_cli_works(
    tmp_path: Path,
) -> None:
    # Cubic x^3 - 2 on (1, 3/2)
    lean_src = export_sturm_lean(
        (Fraction(-2), Fraction(0), Fraction(0), Fraction(1)),
        Fraction(1),
        Fraction(3, 2),
        module_name="Uniform.TempTest.CubeRoot2",
    )
    assert "public import Uniform.Cert.SturmSoundness" in lean_src
    assert "theorem unique_real_root :" in lean_src
    assert "rootCert.unique_real_root" in lean_src

    # CLI test: export-lean-farkas
    farkas_json = tmp_path / "farkas.json"
    farkas_json.write_text(
        json.dumps(
            {
                "matrix": [["1", "0"], ["-1", "0"]],
                "bounds": ["-1/2", "-1/2"],
                "multipliers": ["1", "1"],
            }
        ),
        encoding="utf-8",
    )
    farkas_out = tmp_path / "FarkasOut.lean"
    assert main(["export-lean-farkas", str(farkas_json), "--output", str(farkas_out)]) == 0
    assert "theorem infeasible :" in farkas_out.read_text(encoding="utf-8")

    # CLI test: export-lean-sturm
    sturm_out = tmp_path / "SturmOut.lean"
    assert (
        main(
            [
                "export-lean-sturm",
                "--coeffs=[-2,0,0,1]",
                "--lo",
                "1",
                "--hi",
                "3/2",
                "--output",
                str(sturm_out),
            ]
        )
        == 0
    )
    assert "theorem unique_real_root :" in sturm_out.read_text(encoding="utf-8")


def test_exported_farkas_and_sturm_compile_in_lean4_kernel(tmp_path: Path) -> None:
    lake = _find_lake()
    if lake is None:
        pytest.skip("Lean 4 / lake toolchain not installed")

    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    # 1. Typecheck exported Farkas semantic infeasibility proof in Lean 4.36.0 kernel
    farkas_cert = FarkasCertificate(
        matrix=(
            (Fraction(1), Fraction(2)),
            (Fraction(-1), Fraction(-2)),
        ),
        bounds=(Fraction(-1, 3), Fraction(-1, 6)),
        multipliers=(Fraction(1), Fraction(1)),
    )
    farkas_file = tmp_path / "FarkasKernelCheck.lean"
    farkas_file.write_text(
        export_farkas_lean(farkas_cert, module_name="Uniform.KernelCheck.Farkas"),
        encoding="utf-8",
    )
    proc_f = subprocess.run(
        [lake, "env", "lean", str(farkas_file)],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc_f.returncode == 0, f"Lean Farkas check failed:\n{proc_f.stdout}\n{proc_f.stderr}"

    # 2. Typecheck exported Sturm unique-real-root proof in Lean 4.36.0 kernel (degree-3 x^3 - 2)
    sturm_file = tmp_path / "SturmKernelCheck.lean"
    sturm_file.write_text(
        export_sturm_lean(
            (Fraction(-2), Fraction(0), Fraction(0), Fraction(1)),
            Fraction(1),
            Fraction(3, 2),
            module_name="Uniform.KernelCheck.SturmCubeRoot2",
        ),
        encoding="utf-8",
    )
    proc_s = subprocess.run(
        [lake, "env", "lean", str(sturm_file)],
        cwd=LEAN_DIR,
        env=env,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert proc_s.returncode == 0, f"Lean Sturm check failed:\n{proc_s.stdout}\n{proc_s.stderr}"
