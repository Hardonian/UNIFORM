"""Hardening tests: exact rationals, input validation, determinism, and atomic writes."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import pytest

from scripts.check_secrets import scan_text  # type: ignore[import-not-found]
from uniform_lab.io import atomic_write_text, dump_json, load_json, load_quitting_game
from uniform_lab.lean_exporter import export_lean_certificate
from uniform_lab.quitting import (
    QuittingGame,
    normalize_profile,
    periodic_regret_certificate,
)
from uniform_lab.rational import (
    parse_rational,
    parse_rational_object,
    rational_object,
    rational_object_text,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
SOLAN_PATH = REPO_ROOT / "examples" / "solan_vieille_2002.json"
RAW_PROFILE = [
    [Fraction(1, 4), Fraction(0), Fraction(1, 4), Fraction(0)],
    [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(1, 4)],
]


def test_exact_regret_128_over_6475_and_rescaled_32_over_6475() -> None:
    game = load_quitting_game(SOLAN_PATH)
    profile = normalize_profile(game, RAW_PROFILE)
    raw_cert = periodic_regret_certificate(game, profile)
    assert raw_cert.maximum_regret == Fraction(128, 6475)

    rescaled = QuittingGame(
        players=game.players,
        continuation=tuple(value / 4 for value in game.continuation),
        payoffs={mask: tuple(value / 4 for value in vec) for mask, vec in game.payoffs.items()},
    )
    rescaled_cert = periodic_regret_certificate(rescaled, normalize_profile(rescaled, RAW_PROFILE))
    assert rescaled_cert.maximum_regret == Fraction(32, 6475)
    assert raw_cert.maximum_regret / 4 == rescaled_cert.maximum_regret


def test_rational_num_den_witness_object_is_deterministic() -> None:
    value = Fraction(128, 6475)
    assert rational_object(value) == {"num": 128, "den": 6475}
    assert rational_object_text(value) == '{"den":6475,"num":128}'
    assert parse_rational_object(rational_object(value)) == value
    with pytest.raises(ValueError, match="exactly 'num' and 'den'"):
        parse_rational_object({"num": 1})
    with pytest.raises(ValueError, match="non-zero"):
        parse_rational_object({"num": 1, "den": 0})
    with pytest.raises(ValueError, match="positive"):
        parse_rational_object({"num": 1, "den": -2})
    with pytest.raises(TypeError, match="integer"):
        parse_rational_object({"num": "1", "den": 2})


def test_boundary_probabilities_zero_and_one_accepted() -> None:
    game = load_quitting_game(SOLAN_PATH)
    zero_profile = normalize_profile(game, [[0, 0, 0, 0], [0, 0, 0, 0]])
    assert periodic_regret_certificate(game, zero_profile).values[0][0] == Fraction(0)
    one_profile = normalize_profile(game, [[1, 1, 1, 1], [1, 1, 1, 1]])
    cert = periodic_regret_certificate(game, one_profile)
    assert cert.values[0] == tuple(Fraction(-1) for _ in range(4))


@pytest.mark.parametrize(
    ("raw_profile", "error_match"),
    [
        ([[-1, 0, 0, 0]], r"probabilities must lie in \[0,1\]"),
        ([[2, 0, 0, 0]], r"probabilities must lie in \[0,1\]"),
        ([["1/0", 0, 0, 0]], "invalid rational|denominator"),
        ([[0.5, 0, 0, 0]], "floating-point"),
        ([[], []], "expected 4 probabilities"),
        ([[0, 0, 0, 0, 0]], "expected 4 probabilities"),
    ],
)
def test_malformed_and_out_of_range_profiles_rejected(
    raw_profile: list[list[object]], error_match: str
) -> None:
    game = load_quitting_game(SOLAN_PATH)
    with pytest.raises((ValueError, TypeError), match=error_match):
        normalize_profile(game, raw_profile)


def test_malformed_json_and_nonstandard_numbers_rejected(tmp_path: Path) -> None:
    malformed = tmp_path / "malformed.json"
    malformed.write_text('{"players": 1,', encoding="utf-8")
    with pytest.raises(ValueError, match="malformed JSON"):
        load_json(malformed)

    duplicate = tmp_path / "duplicate.json"
    duplicate.write_text('{"players": 1, "players": 2}', encoding="utf-8")
    with pytest.raises(ValueError, match="duplicate JSON object key"):
        load_json(duplicate)

    nan_file = tmp_path / "nan.json"
    nan_file.write_text('{"value": NaN}', encoding="utf-8")
    with pytest.raises(ValueError, match="non-standard JSON numeric constant"):
        load_json(nan_file)

    with pytest.raises(ValueError):
        parse_rational("1/0")


def test_deterministic_sorted_json_and_atomic_write(tmp_path: Path) -> None:
    target = tmp_path / "witness.json"
    value = {"b": rational_object(Fraction(1, 4)), "a": [Fraction(1, 2)]}
    text = dump_json({"a": [rational_object(Fraction(1, 2))], "b": rational_object(Fraction(1, 4))},
                     target)
    assert text.index('"a"') < text.index('"b"')
    assert target.read_text(encoding="utf-8") == text
    assert list(target.parent.iterdir()) == [target]
    assert value["b"] == {"num": 1, "den": 4}

    atomic_write_text(target, "first\n")
    atomic_write_text(target, "second\n")
    assert target.read_text(encoding="utf-8") == "second\n"
    assert sorted(p.name for p in target.parent.iterdir()) == ["witness.json"]
    assert json.loads(dump_json({"z": 1, "a": 2})) == {"a": 2, "z": 1}


def test_lean_exporter_round_trip_is_deterministic() -> None:
    game = load_quitting_game(SOLAN_PATH)
    profile = normalize_profile(game, RAW_PROFILE)
    cert = periodic_regret_certificate(game, profile)
    first = export_lean_certificate(game, cert, game_name="solan_vieille_2002")
    second = export_lean_certificate(game, cert, game_name="solan_vieille_2002")
    assert first == second
    assert "128 / 6475" in first
    assert "namespace Uniform.SolanVieille2002" in first
    assert "sorry" not in first
    assert "native_decide" not in first


def test_secret_scan_detects_synthetic_token_and_clean_text() -> None:
    assert scan_text("ordinary prose and numbers 128/6475") == []
    token = "ghp_" + ("A" * 36)
    findings = scan_text(f"key = {token}", path="synthetic.txt")
    assert findings == [{"pattern": "github-token", "path": "synthetic.txt", "line": 1}]
