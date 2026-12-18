import json
import os
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from uniform_lab.cli import main
from uniform_lab.io import load_quitting_game
from uniform_lab.lean_exporter import export_lean_certificate
from uniform_lab.quitting import normalize_profile, periodic_regret_certificate


def _find_lake() -> str | None:
    found = shutil.which("lake")
    if found is not None:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    return str(elan_lake) if elan_lake.exists() else None


def test_export_lean_certificate() -> None:
    game = load_quitting_game("examples/one_player_zero.json")
    profile = normalize_profile(game, [[Fraction(0)]])
    cert = periodic_regret_certificate(game, profile)
    code = export_lean_certificate(game, cert, module_name="Uniform.OnePlayerTest")

    assert code.startswith("/-\nCopyright (c) 2026 ")
    assert "Released under Apache 2.0 license as described in the file LICENSE." in code
    assert "Authors: " in code
    assert "\r" not in code
    assert "module" in code
    assert "@[expose] public section" in code
    assert "public import Uniform.Certificate" in code
    assert "import Mathlib.Tactic.NormNum" in code
    assert "import Mathlib.Tactic\n" not in code
    assert "namespace Uniform.OnePlayerTest" in code
    assert "end Uniform.OnePlayerTest" in code
    assert "GeneratedInstance" not in code
    assert "def numPlayers : Nat := 1" in code
    assert "def maximumRegret : ℚ := 0" in code
    assert "theorem phase0_regrets_recomputed :" in code
    assert "theorem certificate_regret_bound :" in code
    assert "theorem maximum_regret_attained" in code
    assert "norm_num" in code
    assert "native_decide" not in code
    assert "sorry" not in code
    assert "admit" not in code
    assert "does not" in code


def test_export_lean_derives_unique_namespace_and_rejects_generic() -> None:
    game = load_quitting_game("examples/one_player_zero.json")
    profile = normalize_profile(game, [[Fraction(0)]])
    cert = periodic_regret_certificate(game, profile)

    derived = export_lean_certificate(game, cert, game_name="solan_vieille_2002")
    assert "namespace Uniform.SolanVieille2002" in derived
    assert "GeneratedInstance" not in derived

    try:
        export_lean_certificate(game, cert, module_name="Uniform.GeneratedInstance")
    except ValueError as exc:
        assert "GeneratedInstance" in str(exc)
    else:
        raise AssertionError("generic GeneratedInstance namespace was accepted")


def test_cli_and_library_namespace_agree_on_edge_cases(tmp_path: Path) -> None:
    game = load_quitting_game("examples/four_player_candidate_164952.json")
    profile_data = [[Fraction(0), Fraction(0), Fraction(0), Fraction(1, 4)]]
    cert = periodic_regret_certificate(game, normalize_profile(game, profile_data))

    profile_file = tmp_path / "profile.json"
    profile_file.write_text(json.dumps([["0", "0", "0", "1/4"]]), encoding="utf-8")

    for stem, expected_ns in [
        ("2_cert", "Uniform._2Cert"),
        ("QuittingInstance", "Uniform.QuittingInstanceP4T1"),
    ]:
        lib_code = export_lean_certificate(game, cert, game_name=stem)
        out_file = tmp_path / f"{stem}.lean"
        rc = main(
            [
                "export-lean",
                "examples/four_player_candidate_164952.json",
                str(profile_file),
                "--output",
                str(out_file),
            ]
        )
        assert rc == 0
        cli_code = out_file.read_text(encoding="utf-8")
        assert f"namespace {expected_ns}" in lib_code
        assert f"namespace {expected_ns}" in cli_code


def test_export_lean_compiles_with_lean_kernel(tmp_path: Path) -> None:
    lake = _find_lake()
    if lake is None:
        pytest.skip("lake not installed in this environment")

    lean_dir = Path(__file__).resolve().parent.parent / "lean"
    if not (lean_dir / ".lake").exists():
        pytest.skip("lean/.lake dependencies not built in this environment")

    game = load_quitting_game("examples/solan_vieille_2002.json")
    profile = normalize_profile(
        game,
        [
            [Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(0)],
            [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4)],
        ],
    )
    cert = periodic_regret_certificate(game, profile)
    code = export_lean_certificate(game, cert, game_name="solan_vieille_2002")

    check_file = tmp_path / "SolanVieilleExportCheck.lean"
    check_file.write_text(
        code
        + "\n#print axioms Uniform.SolanVieille2002.phase0_regrets_recomputed\n"
        + "#print axioms Uniform.SolanVieille2002.certificate_regret_bound\n"
        + "#print axioms Uniform.SolanVieille2002.maximum_regret_attained\n",
        encoding="utf-8",
        newline="\n",
    )

    res = subprocess.run(
        [lake, "env", "lean", str(check_file)],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert res.returncode == 0, f"lake env lean failed:\n{res.stdout}\n{res.stderr}"
    assert "sorryAx" not in res.stdout
    assert "ofReduceBool" not in res.stdout
    assert res.stdout.count("depends on axioms:") == 3


def test_export_lean_rejects_code_injection_in_namespace() -> None:
    game = load_quitting_game("examples/one_player_zero.json")
    profile = normalize_profile(game, [[Fraction(0)]])
    cert = periodic_regret_certificate(game, profile)
    try:
        export_lean_certificate(game, cert, module_name="Uniform.Bad\naxiom injected : False")
    except ValueError as exc:
        assert "Lean identifier" in str(exc)
    else:
        raise AssertionError("invalid Lean namespace was accepted")
