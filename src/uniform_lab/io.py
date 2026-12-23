from __future__ import annotations

import json
import os
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from .absorption import AbsorptionPath, ContinuousHazard, DiscreteJump
from .polytopes import PolytopeFamily, RationalPolytope
from .quitting import QuittingGame
from .rational import Q, parse_rational, vector
from .stochastic import StationaryProfile, StochasticGame


def _reject_json_constant(token: str) -> None:
    raise ValueError(f"non-standard JSON numeric constant {token!r} is forbidden")


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON object key {key!r}")
        result[key] = value
    return result


def load_json(path: str | Path) -> Any:
    """Read strict JSON, rejecting malformed documents, duplicate keys, and NaN/Infinity."""
    source = Path(path)
    try:
        text = source.read_text(encoding="utf-8")
    except OSError as exc:
        raise OSError(f"could not read JSON file {source}: {exc}") from exc
    try:
        return json.loads(
            text,
            parse_constant=_reject_json_constant,
            object_pairs_hook=_reject_duplicate_keys,
        )
    except json.JSONDecodeError as exc:
        message = f"{source}: malformed JSON at line {exc.lineno}, column {exc.colno}: {exc.msg}"
        raise ValueError(message) from exc


def atomic_write_text(path: str | Path, text: str) -> Path:
    """Atomically write UTF-8 text with LF newlines using a same-directory temporary file."""
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temp_name = tempfile.mkstemp(
        prefix=f".{target.name}.", suffix=".tmp", dir=target.parent
    )
    temp_path = Path(temp_name)
    try:
        with os.fdopen(descriptor, "w", encoding="utf-8", newline="\n") as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_path, target)
    except BaseException:
        temp_path.unlink(missing_ok=True)
        raise
    return target


def atomic_write_bytes(path: str | Path, data: bytes) -> Path:
    """Atomically write bytes using a same-directory temporary file."""
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temp_name = tempfile.mkstemp(
        prefix=f".{target.name}.", suffix=".tmp", dir=target.parent
    )
    temp_path = Path(temp_name)
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temp_path, target)
    except BaseException:
        temp_path.unlink(missing_ok=True)
        raise
    return target


def dump_json(value: Any, path: str | Path | None = None) -> str:
    text = json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if path is not None:
        atomic_write_text(path, text)
    return text


def load_quitting_game(path: str | Path) -> QuittingGame:
    data = load_json(path)
    if not isinstance(data, Mapping):
        raise TypeError("game file must contain a JSON object")
    schema = data.get("schema")
    if schema not in (None, "uniform.quitting-game/v1"):
        raise ValueError(f"unsupported game schema {schema!r}")
    return QuittingGame.from_dict(data)


def load_polytope_families(game: QuittingGame, path: str | Path) -> dict[int, PolytopeFamily]:
    data = load_json(path)
    if not isinstance(data, Mapping) or data.get("schema") != "uniform.essential-aps-input/v1":
        raise ValueError("unsupported essential-APS input schema")
    raw_sets = data.get("sets")
    if not isinstance(raw_sets, Mapping):
        raise TypeError("sets must be an object keyed by player index")
    result: dict[int, PolytopeFamily] = {}
    for raw_player, raw_family in raw_sets.items():
        player = int(raw_player)
        if not 0 <= player < game.players:
            raise ValueError(f"player index {player} is outside the game")
        if not isinstance(raw_family, list):
            raise TypeError(f"sets[{player}] must be an array of polytopes")
        polytopes: list[RationalPolytope] = []
        for polytope_index, raw_polytope in enumerate(raw_family):
            if not isinstance(raw_polytope, Mapping):
                raise TypeError(f"sets[{player}][{polytope_index}] must be an object")
            raw_vertices = raw_polytope.get("vertices")
            if not isinstance(raw_vertices, list):
                raise TypeError(f"sets[{player}][{polytope_index}].vertices must be an array")
            vertices = tuple(
                vector(
                    raw_vertex,
                    length=game.players,
                    field=f"sets[{player}][{polytope_index}].vertices[{vertex_index}]",
                )
                for vertex_index, raw_vertex in enumerate(raw_vertices)
            )
            polytopes.append(RationalPolytope(vertices))
        result[player] = PolytopeFamily(tuple(polytopes))
    return result


def load_absorption_path(game: QuittingGame, path: str | Path) -> AbsorptionPath:
    data = load_json(path)
    if not isinstance(data, Mapping) or data.get("schema") != "uniform.absorption-path/v1":
        raise ValueError("unsupported absorption-path schema")
    raw_pieces = data.get("pieces")
    if not isinstance(raw_pieces, list):
        raise TypeError("absorption path pieces must be an array")
    pieces: list[ContinuousHazard | DiscreteJump] = []
    for index, raw in enumerate(raw_pieces):
        if not isinstance(raw, Mapping):
            raise TypeError(f"pieces[{index}] must be an object")
        kind = raw.get("kind")
        if kind == "continuous":
            density_raw = raw.get("density")
            if not isinstance(density_raw, Mapping):
                raise TypeError(f"pieces[{index}].density must be an object")
            density = {
                int(mask): parse_rational(value, field=f"pieces[{index}].density[{mask}]")
                for mask, value in density_raw.items()
            }
            pieces.append(
                ContinuousHazard(
                    parse_rational(raw.get("start"), field=f"pieces[{index}].start"),
                    parse_rational(raw.get("end"), field=f"pieces[{index}].end"),
                    density,
                )
            )
        elif kind == "jump":
            pieces.append(
                DiscreteJump(
                    parse_rational(raw.get("at"), field=f"pieces[{index}].at"),
                    vector(
                        raw.get("quit_probabilities"),
                        length=game.players,
                        field=f"pieces[{index}].quit_probabilities",
                    ),
                )
            )
        else:
            raise ValueError(f"pieces[{index}]: unknown kind {kind!r}")
    return AbsorptionPath(game, pieces)


def _joint_key(text: object, players: int) -> tuple[int, tuple[int, ...]]:
    if not isinstance(text, str) or "|" not in text:
        raise ValueError("stochastic keys must use 'state|action,action' syntax")
    state_text, actions_text = text.split("|", 1)
    actions = tuple(int(value) for value in actions_text.split(","))
    if len(actions) != players:
        raise ValueError(f"joint action key {text!r} has the wrong dimension")
    return int(state_text), actions


def load_stochastic_game(path: str | Path) -> StochasticGame:
    data = load_json(path)
    if not isinstance(data, Mapping) or data.get("schema") != "uniform.stochastic-game/v1":
        raise ValueError("unsupported stochastic-game schema")
    states = data.get("states")
    action_counts = data.get("action_counts")
    if isinstance(states, bool) or not isinstance(states, int):
        raise TypeError("states must be an integer")
    if not isinstance(action_counts, list) or any(
        isinstance(value, bool) or not isinstance(value, int) for value in action_counts
    ):
        raise TypeError("action_counts must be an integer array")
    players = len(action_counts)
    payoffs_raw, transitions_raw = data.get("payoffs"), data.get("transitions")
    if not isinstance(payoffs_raw, Mapping) or not isinstance(transitions_raw, Mapping):
        raise TypeError("payoffs and transitions must be objects")
    payoffs = {
        _joint_key(key, players): vector(value, length=players, field=f"payoffs[{key}]")
        for key, value in payoffs_raw.items()
    }
    transitions = {
        _joint_key(key, players): vector(value, length=states, field=f"transitions[{key}]")
        for key, value in transitions_raw.items()
    }
    return StochasticGame(states, tuple(action_counts), payoffs, transitions)


def load_stationary_profile(game: StochasticGame, path: str | Path) -> StationaryProfile:
    data = load_json(path)
    raw = data.get("profile") if isinstance(data, Mapping) else data
    if not isinstance(raw, list) or len(raw) != game.states:
        raise ValueError("stationary profile has the wrong state dimension")
    rows: list[tuple[tuple[Q, ...], ...]] = []
    for state, state_profile in enumerate(raw):
        if not isinstance(state_profile, list) or len(state_profile) != game.players:
            raise ValueError(f"profile[{state}] must contain one distribution per player")
        rows.append(
            tuple(
                vector(
                    probabilities,
                    length=game.action_counts[player],
                    field=f"profile[{state}][{player}]",
                )
                for player, probabilities in enumerate(state_profile)
            )
        )
    result = tuple(rows)
    game.validate_profile(result)
    return result
