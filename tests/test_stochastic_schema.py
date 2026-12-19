"""Tests for schemas/stochastic_game_v1.schema.json and uniform_lab.stochastic_schema."""

from __future__ import annotations

import json
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

import pytest
from jsonschema.validators import validator_for

from uniform_lab.stochastic_schema import (
    quitting_to_stochastic_game,
    rescale_to_unit_bound,
    validate_stochastic_game,
)

REPO_ROOT = Path(__file__).resolve().parent.parent
SCHEMA_PATH = REPO_ROOT / "schemas" / "stochastic_game_v1.schema.json"


def _load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def _validate_jsonschema(doc: dict) -> None:
    schema = _load_json(SCHEMA_PATH)
    validator_for(schema)(schema).validate(doc)


def test_one_player_zero_round_trip() -> None:
    quitting = _load_json(REPO_ROOT / "examples" / "one_player_zero.json")
    sg = quitting_to_stochastic_game(quitting)

    _validate_jsonschema(sg)
    summary = validate_stochastic_game(sg)

    assert summary["players"] == 1
    assert summary["state_count"] == 2  # play + abs_1
    assert summary["absorbing_states"] == ["abs_1"]
    assert sg["payoff_bound"] == "1"
    assert sg["scale_factor"] == "1"
    assert sg["payoffs"]["play"]["continue"] == ["0"]
    assert sg["payoffs"]["play"]["quit"] == ["0"]
    assert sg["payoffs"]["abs_1"]["stay"] == ["0"]

    rescaled = rescale_to_unit_bound(sg)
    _validate_jsonschema(rescaled)
    assert rescaled["payoff_bound"] == "1"
    assert rescaled["scale_factor"] == "1"
    assert rescaled["payoffs"]["play"]["quit"] == ["0"]


def test_solan_vieille_2002_round_trip_and_rescaling() -> None:
    quitting = _load_json(REPO_ROOT / "examples" / "solan_vieille_2002.json")
    citation = {
        "authors": ["Eilon Solan", "Nicolas Vieille"],
        "title": "Quitting games - an example",
        "venue": "International Journal of Game Theory 31, 365-381",
        "year": 2002,
        "doi_or_url": "https://www.math.tau.ac.il/~eilons/notequitting4.pdf",
    }
    sg = quitting_to_stochastic_game(quitting, citation=citation)

    _validate_jsonschema(sg)
    summary = validate_stochastic_game(sg)

    assert summary["players"] == 4
    assert summary["state_count"] == 16  # play + abs_1..abs_15
    assert len(summary["absorbing_states"]) == 15
    assert sg["payoff_bound"] == "4"
    assert sg["scale_factor"] == "1/4"

    # Spot-check lossless mask mapping: mask 1 = player 1 quits -> [1, 4, 0, 0]
    assert sg["payoffs"]["play"]["quit,continue,continue,continue"] == ["1", "4", "0", "0"]
    assert sg["transitions"]["play"]["quit,continue,continue,continue"] == {"abs_1": "1"}
    assert sg["payoffs"]["abs_1"]["stay,stay,stay,stay"] == ["1", "4", "0", "0"]
    # Mask 15 = all quit -> [-1, -1, -1, -1]
    assert sg["payoffs"]["play"]["quit,quit,quit,quit"] == ["-1", "-1", "-1", "-1"]
    assert sg["transitions"]["play"]["quit,quit,quit,quit"] == {"abs_15": "1"}

    # Exact 1/4 rescaling into [-1, 1]
    original_snapshot = deepcopy(sg)
    rescaled = rescale_to_unit_bound(sg)
    assert sg == original_snapshot  # input not mutated

    _validate_jsonschema(rescaled)
    assert rescaled["payoff_bound"] == "1"
    assert rescaled["scale_factor"] == "1"
    assert rescaled["payoffs"]["play"]["quit,continue,continue,continue"] == [
        "1/4",
        "1",
        "0",
        "0",
    ]
    assert rescaled["payoffs"]["play"]["quit,quit,quit,quit"] == [
        "-1/4",
        "-1/4",
        "-1/4",
        "-1/4",
    ]

    # Verify every rescaled payoff is in [-1, 1] and equals exact (1/4) * original
    for state_id, profiles in sg["payoffs"].items():
        for pkey, orig_vec in profiles.items():
            new_vec = rescaled["payoffs"][state_id][pkey]
            for orig_s, new_s in zip(orig_vec, new_vec, strict=True):
                orig_q = Fraction(orig_s)
                new_q = Fraction(new_s)
                assert new_q == orig_q * Fraction(1, 4)
                assert abs(new_q) <= Fraction(1)


def _minimal_valid_sg() -> dict:
    return quitting_to_stochastic_game(_load_json(REPO_ROOT / "examples" / "one_player_zero.json"))


def test_negative_probabilities_not_summing_to_one() -> None:
    sg = _minimal_valid_sg()
    sg["transitions"]["play"]["continue"] = {"play": "1/3", "abs_1": "1/3"}
    with pytest.raises(ValueError, match="sum exactly to 1"):
        validate_stochastic_game(sg)


def test_negative_probability_rejected() -> None:
    sg = _minimal_valid_sg()
    sg["transitions"]["play"]["continue"] = {"play": "3/2", "abs_1": "-1/2"}
    with pytest.raises(ValueError, match="non-negative"):
        validate_stochastic_game(sg)


def test_negative_payoff_exceeding_bound() -> None:
    sg = _minimal_valid_sg()
    sg["payoffs"]["play"]["quit"] = ["3/2"]  # exceeds payoff_bound = 1
    with pytest.raises(ValueError, match="exceeds payoff_bound"):
        validate_stochastic_game(sg)


def test_negative_missing_state_action_entry_transitions() -> None:
    sg = _minimal_valid_sg()
    del sg["transitions"]["play"]["quit"]
    with pytest.raises(ValueError, match="action profile mismatch"):
        validate_stochastic_game(sg)


def test_negative_missing_state_action_entry_payoffs() -> None:
    sg = _minimal_valid_sg()
    del sg["payoffs"]["play"]["continue"]
    with pytest.raises(ValueError, match="action profile mismatch"):
        validate_stochastic_game(sg)


def test_negative_mismatched_scale_factor() -> None:
    sg = _minimal_valid_sg()
    sg["payoff_bound"] = "4"
    sg["scale_factor"] = "1/2"
    with pytest.raises(ValueError, match="scale_factor"):
        validate_stochastic_game(sg)


def test_negative_absorbing_state_leaves_self() -> None:
    sg = _minimal_valid_sg()
    sg["transitions"]["abs_1"]["stay"] = {"play": "1"}
    with pytest.raises(ValueError, match="absorbing state cannot transition"):
        validate_stochastic_game(sg)


def test_negative_float_rejected() -> None:
    sg = _minimal_valid_sg()
    sg["payoffs"]["play"]["quit"] = [0.5]
    with pytest.raises(ValueError, match="expected exact rational string"):
        validate_stochastic_game(sg)
