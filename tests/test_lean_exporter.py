from fractions import Fraction

from uniform_lab.io import load_quitting_game
from uniform_lab.lean_exporter import export_lean_certificate
from uniform_lab.quitting import normalize_profile, periodic_regret_certificate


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
