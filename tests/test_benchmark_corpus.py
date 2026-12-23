"""Validation tests for the canonical benchmark corpus under examples/benchmarks/."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from jsonschema.validators import validator_for

from uniform_lab.stochastic_schema import rescale_to_unit_bound, validate_stochastic_game

REPO_ROOT = Path(__file__).resolve().parent.parent
BENCHMARKS_DIR = REPO_ROOT / "examples" / "benchmarks"
MANIFEST_PATH = BENCHMARKS_DIR / "manifest.json"
SCHEMA_PATH = REPO_ROOT / "schemas" / "stochastic_game_v1.schema.json"

REQUIRED_MANIFEST_FIELDS = {
    "id",
    "file",
    "authors",
    "title",
    "venue",
    "year",
    "doi_or_url",
    "game_class",
    "payoff_bound",
    "scale_factor",
    "witness_status",
}


def _load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def test_benchmark_manifest_citation_completeness() -> None:
    manifest = _load_json(MANIFEST_PATH)
    entries = manifest.get("benchmarks")
    assert isinstance(entries, list) and len(entries) >= 3

    seen_ids: set[str] = set()
    for entry in entries:
        missing = REQUIRED_MANIFEST_FIELDS - set(entry.keys())
        assert not missing, f"benchmark {entry.get('id')!r} missing fields: {sorted(missing)}"
        assert entry["id"] not in seen_ids
        seen_ids.add(entry["id"])

        assert isinstance(entry["authors"], list) and len(entry["authors"]) >= 1
        assert all(isinstance(a, str) and a.strip() for a in entry["authors"])
        assert isinstance(entry["title"], str) and entry["title"].strip()
        assert isinstance(entry["venue"], str) and entry["venue"].strip()
        assert isinstance(entry["year"], int) and 1900 <= entry["year"] <= 2100
        assert isinstance(entry["doi_or_url"], str) and entry["doi_or_url"].startswith("https://")
        assert isinstance(entry["game_class"], str) and entry["game_class"].strip()
        assert isinstance(entry["witness_status"], str) and entry["witness_status"].strip()

    assert {"solan_vieille_2002", "solan_1999", "big_match_1968"} <= seen_ids


def test_verified_benchmarks_validate_against_schema_and_adapter() -> None:
    manifest = _load_json(MANIFEST_PATH)
    schema = _load_json(SCHEMA_PATH)
    validator = validator_for(schema)(schema)

    verified_count = 0
    for entry in manifest["benchmarks"]:
        if entry["witness_status"] == "stub_needs_source_verification":
            assert entry["file"] is None
            assert entry["payoff_bound"] is None
            assert entry["scale_factor"] is None
            continue

        assert isinstance(entry["file"], str) and entry["file"].endswith(".json")
        game_path = BENCHMARKS_DIR / entry["file"]
        assert game_path.exists(), f"missing benchmark file: {game_path}"

        doc = _load_json(game_path)
        validator.validate(doc)
        summary = validate_stochastic_game(doc)

        assert doc["payoff_bound"] == entry["payoff_bound"]
        assert doc["scale_factor"] == entry["scale_factor"]
        assert summary["payoff_bound"] == entry["payoff_bound"]
        assert summary["scale_factor"] == entry["scale_factor"]

        assert "citation" in doc
        for key in ("authors", "title", "venue", "year", "doi_or_url"):
            assert doc["citation"][key] == entry[key]

        rescaled = rescale_to_unit_bound(doc)
        validator.validate(rescaled)
        for state_payoffs in rescaled["payoffs"].values():
            for vec in state_payoffs.values():
                for val in vec:
                    assert abs(Fraction(val)) <= Fraction(1)

        verified_count += 1

    assert verified_count >= 2
