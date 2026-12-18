"""Real Lean 4 compile and axiom gate for freshly exported quitting-game certificates."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

import pytest

from uniform_lab.io import load_quitting_game
from uniform_lab.lean_exporter import export_lean_certificate, resolve_namespace
from uniform_lab.quitting import QuittingGame, normalize_profile, periodic_regret_certificate

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = REPO_ROOT / "lean"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TOKENS = ("sorry", "sorryAx", "admit", "native_decide", "Lean.ofReduceBool")

_AXIOM_DEPS_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
_NO_AXIOMS_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def _lean_env_and_lake() -> tuple[dict[str, str], str | None]:
    """Return an environment with ``~/.elan/bin`` prepended and the resolved ``lake`` path."""
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        current_path = env.get("PATH", "")
        if str(elan_bin) not in current_path.split(os.pathsep):
            env["PATH"] = f"{elan_bin}{os.pathsep}{current_path}" if current_path else str(elan_bin)
    lake = shutil.which("lake", path=env.get("PATH"))
    return env, lake


def _parse_axioms_output(stdout: str) -> dict[str, set[str]]:
    """Parse ``#print axioms`` lines into ``{theorem_name: {axiom, ...}}``."""
    parsed: dict[str, set[str]] = {}
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if match := _AXIOM_DEPS_RE.match(line):
            name = match.group(1)
            axioms = {item.strip() for item in match.group(2).split(",") if item.strip()}
            parsed[name] = axioms
        elif match := _NO_AXIOMS_RE.match(line):
            parsed[match.group(1)] = set()
    return parsed


def _compile_and_audit_certificate(
    game: QuittingGame,
    profile_raw: list[list[Fraction]],
    *,
    game_name: str,
    expected_namespace: str,
    filename: str,
) -> None:
    env, lake = _lean_env_and_lake()
    if lake is None:
        pytest.skip("lake is absent from PATH")

    profile = normalize_profile(game, profile_raw)
    cert = periodic_regret_certificate(game, profile)
    namespace = resolve_namespace(None, game_name, game.players, cert.period)
    assert namespace == expected_namespace

    code = export_lean_certificate(game, cert, game_name=game_name)
    assert f"namespace {expected_namespace}" in code
    assert f"end {expected_namespace}" in code
    for forbidden in FORBIDDEN_TOKENS:
        assert forbidden not in code, f"generated Lean source contained forbidden token {forbidden}"

    theorem_names = [
        *(f"{namespace}.phase{idx}_regrets_recomputed" for idx in range(cert.period)),
        f"{namespace}.certificate_regret_bound",
        f"{namespace}.maximum_regret_attained",
    ]
    axiom_commands = "\n".join(f"#print axioms {name}" for name in theorem_names)

    with tempfile.TemporaryDirectory(prefix="uniform_lean_gate_") as tmp_dir:
        target = Path(tmp_dir) / filename
        target.write_text(f"{code}\n{axiom_commands}\n", encoding="utf-8", newline="\n")
        completed = subprocess.run(
            [lake, "env", "lean", str(target)],
            cwd=LEAN_DIR,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )

    assert completed.returncode == 0, (
        f"lake env lean failed for {filename} (rc={completed.returncode}):\n"
        f"STDOUT:\n{completed.stdout}\nSTDERR:\n{completed.stderr}"
    )

    combined_output = f"{completed.stdout}\n{completed.stderr}"
    for forbidden in FORBIDDEN_TOKENS:
        assert forbidden not in combined_output, (
            f"Lean compiler output contained forbidden token {forbidden}:\n{combined_output}"
        )

    parsed_axioms = _parse_axioms_output(completed.stdout)
    for theorem_name in theorem_names:
        assert theorem_name in parsed_axioms, (
            f"Missing #print axioms output for {theorem_name}.\nSTDOUT:\n{completed.stdout}"
        )
        disallowed = parsed_axioms[theorem_name] - ALLOWED_AXIOMS
        assert not disallowed, (
            f"Theorem {theorem_name} depends on disallowed axioms {sorted(disallowed)}: "
            f"{sorted(parsed_axioms[theorem_name])}"
        )


@pytest.mark.lean
def test_one_player_zero_export_compiles_and_passes_axiom_gate() -> None:
    game = load_quitting_game(REPO_ROOT / "examples" / "one_player_zero.json")
    _compile_and_audit_certificate(
        game,
        [[Fraction(0)]],
        game_name="one_player_zero",
        expected_namespace="Uniform.OnePlayerZero",
        filename="OnePlayerZeroGate.lean",
    )


@pytest.mark.lean
def test_solan_vieille_2002_export_compiles_and_passes_axiom_gate() -> None:
    game = load_quitting_game(REPO_ROOT / "examples" / "solan_vieille_2002.json")
    # Small exact rational period-2 witness (x = 1/4, z = 1/4), max regret = 128/6475.
    _compile_and_audit_certificate(
        game,
        [
            [Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(0)],
            [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4)],
        ],
        game_name="solan_vieille_2002",
        expected_namespace="Uniform.SolanVieille2002",
        filename="SolanVieille2002Gate.lean",
    )


@pytest.mark.lean
def test_digit_leading_synthetic_fixture_export_compiles_and_passes_axiom_gate() -> None:
    synthetic_game = QuittingGame(
        players=2,
        continuation=(Fraction(0), Fraction(0)),
        payoffs={
            1: (Fraction(1, 2), Fraction(-1, 2)),
            2: (Fraction(-1, 2), Fraction(1, 2)),
            3: (Fraction(1, 3), Fraction(1, 3)),
        },
        title="2026 digit-leading synthetic fixture",
    )
    _compile_and_audit_certificate(
        synthetic_game,
        [
            [Fraction(1, 3), Fraction(1, 2)],
            [Fraction(1, 2), Fraction(1, 4)],
        ],
        game_name="2026_digit_leading_fixture",
        expected_namespace="Uniform._2026DigitLeadingFixture",
        filename="DigitLeadingFixtureGate.lean",
    )
