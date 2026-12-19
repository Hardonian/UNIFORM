"""Pure-Python validator and adapters for the ``stochastic_game_v1`` JSON schema.

This module is strictly additive and dependency-free (Python stdlib only). It
models general finite multiplayer stochastic games with public states,
state-dependent action sets, exact rational transition probabilities and
payoffs, explicit bounded-payoff rescaling into ``[-1, 1]``, and optional
literature citations.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from copy import deepcopy
from fractions import Fraction
from itertools import product
from typing import Any

from .rational import parse_rational, rational_text

SCHEMA_ID = "stochastic_game_v1"

_ALLOWED_TOP_LEVEL_KEYS = frozenset(
    {
        "schema",
        "title",
        "description",
        "initial_state",
        "players",
        "states",
        "actions_per_state",
        "transitions",
        "payoffs",
        "payoff_bound",
        "scale_factor",
        "citation",
    }
)
_REQUIRED_TOP_LEVEL_KEYS = frozenset(
    {
        "schema",
        "players",
        "states",
        "actions_per_state",
        "transitions",
        "payoffs",
        "payoff_bound",
        "scale_factor",
    }
)
_CITATION_KEYS = frozenset({"authors", "title", "venue", "year", "doi_or_url"})


def _parse_rational_str(value: object, *, field: str) -> Fraction:
    """Parse an exact rational string ``num`` or ``num/den`` via ``Fraction``."""
    if not isinstance(value, str):
        raise ValueError(
            f"{field}: expected exact rational string 'num/den', got {type(value).__name__}"
        )
    try:
        return parse_rational(value, field=field)
    except (TypeError, ValueError) as exc:
        raise ValueError(str(exc)) from exc


def _parse_states(raw_states: object) -> tuple[list[str], set[str]]:
    """Return ``(ordered_state_ids, absorbing_state_ids)``."""
    if not isinstance(raw_states, list) or not raw_states:
        raise ValueError("states: must be a non-empty list of state IDs or state objects")

    state_ids: list[str] = []
    seen: set[str] = set()
    absorbing: set[str] = set()

    for idx, entry in enumerate(raw_states):
        if isinstance(entry, str):
            state_id = entry
            is_absorbing = False
        elif isinstance(entry, Mapping):
            extra = set(entry.keys()) - {"id", "absorbing"}
            if extra:
                raise ValueError(f"states[{idx}]: unexpected keys {sorted(extra)}")
            raw_id = entry.get("id")
            if not isinstance(raw_id, str) or not raw_id:
                raise ValueError(f"states[{idx}].id: must be a non-empty string")
            state_id = raw_id
            raw_abs = entry.get("absorbing", False)
            if not isinstance(raw_abs, bool):
                raise ValueError(f"states[{idx}].absorbing: must be a boolean")
            is_absorbing = raw_abs
        else:
            raise ValueError(f"states[{idx}]: expected string or state object")

        if not state_id:
            raise ValueError(f"states[{idx}]: state ID must be non-empty")
        if state_id in seen:
            raise ValueError(f"states: duplicate state ID {state_id!r}")
        seen.add(state_id)
        state_ids.append(state_id)
        if is_absorbing:
            absorbing.add(state_id)

    return state_ids, absorbing


def _validate_citation(raw_citation: object) -> None:
    if not isinstance(raw_citation, Mapping):
        raise ValueError("citation: must be an object")
    keys = set(raw_citation.keys())
    missing = _CITATION_KEYS - keys
    extra = keys - _CITATION_KEYS
    if missing:
        raise ValueError(f"citation: missing required keys {sorted(missing)}")
    if extra:
        raise ValueError(f"citation: unexpected keys {sorted(extra)}")

    authors = raw_citation["authors"]
    if (
        not isinstance(authors, list)
        or not authors
        or not all(isinstance(a, str) and a.strip() for a in authors)
    ):
        raise ValueError("citation.authors: must be a non-empty list of non-empty strings")

    for str_field in ("title", "venue", "doi_or_url"):
        val = raw_citation[str_field]
        if not isinstance(val, str) or not val.strip():
            raise ValueError(f"citation.{str_field}: must be a non-empty string")

    year = raw_citation["year"]
    if isinstance(year, bool) or not isinstance(year, int) or not (1900 <= year <= 2100):
        raise ValueError("citation.year: must be an integer between 1900 and 2100")


def _profile_key(actions: Sequence[str]) -> str:
    return ",".join(actions)


def validate_stochastic_game(data: Mapping[str, Any]) -> dict[str, Any]:
    """Validate a ``stochastic_game_v1`` document structurally and mathematically.

    Checks:
    - Required and allowed top-level fields and ``schema == "stochastic_game_v1"``.
    - Positive integer player count and unique non-empty state IDs.
    - Complete, non-empty, player-indexed ``actions_per_state`` for every state.
    - Exact rational ``payoff_bound > 0`` and ``scale_factor == 1 / payoff_bound``.
    - Complete ``transitions`` and ``payoffs`` covering every ``(state, action_profile)``.
    - Non-negative transition probabilities summing **exactly** to ``1`` per profile,
      targeting valid state IDs (and self-looping with probability ``1`` on absorbing states).
    - Exact rational payoffs of dimension ``players`` satisfying ``|payoff| <= payoff_bound``.
    - Optional ``citation`` block completeness when present.

    Returns a summary dictionary on success and raises ``ValueError`` on any violation.
    """
    if not isinstance(data, Mapping):
        raise ValueError("stochastic game document must be a JSON object")

    keys = set(data.keys())
    missing_top = _REQUIRED_TOP_LEVEL_KEYS - keys
    extra_top = keys - _ALLOWED_TOP_LEVEL_KEYS
    if missing_top:
        raise ValueError(f"missing required top-level keys: {sorted(missing_top)}")
    if extra_top:
        raise ValueError(f"unexpected top-level keys: {sorted(extra_top)}")

    if data["schema"] != SCHEMA_ID:
        raise ValueError(f"schema: expected {SCHEMA_ID!r}, got {data['schema']!r}")

    players = data["players"]
    if isinstance(players, bool) or not isinstance(players, int) or players < 1:
        raise ValueError("players: must be an integer >= 1")

    state_ids, absorbing_states = _parse_states(data["states"])
    state_set = set(state_ids)

    if "initial_state" in data:
        init_state = data["initial_state"]
        if not isinstance(init_state, str) or init_state not in state_set:
            raise ValueError(f"initial_state: {init_state!r} is not a declared state")

    if "title" in data and (not isinstance(data["title"], str) or not data["title"].strip()):
        raise ValueError("title: must be a non-empty string")
    if "description" in data and not isinstance(data["description"], str):
        raise ValueError("description: must be a string")

    if "citation" in data:
        _validate_citation(data["citation"])

    payoff_bound = _parse_rational_str(data["payoff_bound"], field="payoff_bound")
    if payoff_bound <= 0:
        raise ValueError(f"payoff_bound: must be strictly positive, got {payoff_bound}")

    scale_factor = _parse_rational_str(data["scale_factor"], field="scale_factor")
    expected_scale = Fraction(1, 1) / payoff_bound
    if scale_factor != expected_scale:
        raise ValueError(
            f"scale_factor: expected 1/payoff_bound = {rational_text(expected_scale)!r}, "
            f"got {rational_text(scale_factor)!r}"
        )

    raw_actions = data["actions_per_state"]
    if not isinstance(raw_actions, Mapping):
        raise ValueError("actions_per_state: must be an object mapping state IDs to action lists")
    if set(raw_actions.keys()) != state_set:
        missing_states = sorted(state_set - set(raw_actions.keys()))
        extra_states = sorted(set(raw_actions.keys()) - state_set)
        raise ValueError(
            "actions_per_state: state key mismatch "
            f"(missing={missing_states}, extra={extra_states})"
        )

    expected_profiles: dict[str, set[str]] = {}
    for state_id in state_ids:
        per_player = raw_actions[state_id]
        if not isinstance(per_player, list) or len(per_player) != players:
            raise ValueError(
                f"actions_per_state[{state_id!r}]: expected list of length {players}"
            )
        parsed_action_lists: list[list[str]] = []
        for p_idx, action_list in enumerate(per_player):
            if (
                not isinstance(action_list, list)
                or not action_list
                or not all(isinstance(a, str) and a for a in action_list)
            ):
                raise ValueError(
                    f"actions_per_state[{state_id!r}][{p_idx}]: "
                    "must be a non-empty list of non-empty action strings"
                )
            if len(set(action_list)) != len(action_list):
                raise ValueError(
                    f"actions_per_state[{state_id!r}][{p_idx}]: duplicate action names"
                )
            if any("," in a for a in action_list):
                raise ValueError(
                    f"actions_per_state[{state_id!r}][{p_idx}]: action names must not contain ','"
                )
            parsed_action_lists.append(action_list)
        expected_profiles[state_id] = {
            _profile_key(combo) for combo in product(*parsed_action_lists)
        }

    raw_transitions = data["transitions"]
    raw_payoffs = data["payoffs"]
    if not isinstance(raw_transitions, Mapping):
        raise ValueError("transitions: must be an object")
    if not isinstance(raw_payoffs, Mapping):
        raise ValueError("payoffs: must be an object")

    if set(raw_transitions.keys()) != state_set:
        raise ValueError(
            "transitions: state keys must match declared states "
            f"(missing={sorted(state_set - set(raw_transitions.keys()))}, "
            f"extra={sorted(set(raw_transitions.keys()) - state_set)})"
        )
    if set(raw_payoffs.keys()) != state_set:
        raise ValueError(
            "payoffs: state keys must match declared states "
            f"(missing={sorted(state_set - set(raw_payoffs.keys()))}, "
            f"extra={sorted(set(raw_payoffs.keys()) - state_set)})"
        )

    total_profiles = 0
    for state_id in state_ids:
        trans_state = raw_transitions[state_id]
        pay_state = raw_payoffs[state_id]
        if not isinstance(trans_state, Mapping):
            raise ValueError(f"transitions[{state_id!r}]: must be an object")
        if not isinstance(pay_state, Mapping):
            raise ValueError(f"payoffs[{state_id!r}]: must be an object")

        exp = expected_profiles[state_id]
        if set(trans_state.keys()) != exp:
            raise ValueError(
                f"transitions[{state_id!r}]: action profile mismatch "
                f"(missing={sorted(exp - set(trans_state.keys()))}, "
                f"extra={sorted(set(trans_state.keys()) - exp)})"
            )
        if set(pay_state.keys()) != exp:
            raise ValueError(
                f"payoffs[{state_id!r}]: action profile mismatch "
                f"(missing={sorted(exp - set(pay_state.keys()))}, "
                f"extra={sorted(set(pay_state.keys()) - exp)})"
            )

        for profile_key in sorted(exp):
            total_profiles += 1
            dist = trans_state[profile_key]
            if not isinstance(dist, Mapping) or not dist:
                raise ValueError(
                    f"transitions[{state_id!r}][{profile_key!r}]: must be a non-empty object"
                )
            prob_sum = Fraction(0)
            for next_state, raw_prob in dist.items():
                if not isinstance(next_state, str) or next_state not in state_set:
                    raise ValueError(
                        f"transitions[{state_id!r}][{profile_key!r}]: "
                        f"unknown target state {next_state!r}"
                    )
                prob = _parse_rational_str(
                    raw_prob,
                    field=f"transitions[{state_id!r}][{profile_key!r}][{next_state!r}]",
                )
                if prob < 0:
                    raise ValueError(
                        f"transitions[{state_id!r}][{profile_key!r}][{next_state!r}]: "
                        f"probability must be non-negative, got {prob}"
                    )
                if state_id in absorbing_states and next_state != state_id and prob != 0:
                    raise ValueError(
                        f"transitions[{state_id!r}][{profile_key!r}]: "
                        f"absorbing state cannot transition to {next_state!r} "
                        f"with probability {prob}"
                    )
                prob_sum += prob
            if prob_sum != Fraction(1):
                raise ValueError(
                    f"transitions[{state_id!r}][{profile_key!r}]: "
                    f"probabilities must sum exactly to 1, got {rational_text(prob_sum)}"
                )

            pay_vec = pay_state[profile_key]
            if not isinstance(pay_vec, list) or len(pay_vec) != players:
                raise ValueError(
                    f"payoffs[{state_id!r}][{profile_key!r}]: expected vector of length {players}"
                )
            for p_idx, raw_val in enumerate(pay_vec):
                val = _parse_rational_str(
                    raw_val,
                    field=f"payoffs[{state_id!r}][{profile_key!r}][{p_idx}]",
                )
                if abs(val) > payoff_bound:
                    raise ValueError(
                        f"payoffs[{state_id!r}][{profile_key!r}][{p_idx}]: "
                        f"|{rational_text(val)}| exceeds payoff_bound {rational_text(payoff_bound)}"
                    )

    return {
        "schema": SCHEMA_ID,
        "players": players,
        "state_count": len(state_ids),
        "absorbing_states": sorted(absorbing_states),
        "profile_count": total_profiles,
        "payoff_bound": rational_text(payoff_bound),
        "scale_factor": rational_text(scale_factor),
    }


def quitting_to_stochastic_game(
    quitting_data: Mapping[str, Any],
    *,
    citation: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Losslessly convert a UNIFORM quitting-game JSON dict into ``stochastic_game_v1``.

    Maps the non-absorbing stage to state ``"play"`` with actions ``["continue", "quit"]``
    per player, and each nonzero quitting bitmask ``m`` (where bit ``i`` indicates player
    ``i`` quits) to an absorbing state ``f"abs_{m}"`` with a single ``"stay"`` action
    and exact self-loop transition probability ``"1"``.

    Explicitly emits ``payoff_bound`` (``max |payoff|``, or ``"1"`` if all payoffs are 0)
    and ``scale_factor`` (``1 / payoff_bound``).
    """
    players = quitting_data.get("players")
    if isinstance(players, bool) or not isinstance(players, int) or players < 1:
        raise ValueError("quitting_data.players: must be an integer >= 1")

    raw_cont = quitting_data.get("continuation")
    if not isinstance(raw_cont, list) or len(raw_cont) != players:
        raise ValueError(f"quitting_data.continuation: expected list of length {players}")
    continuation = [
        parse_rational(v, field=f"continuation[{i}]") for i, v in enumerate(raw_cont)
    ]

    raw_payoffs = quitting_data.get("payoffs")
    if not isinstance(raw_payoffs, Mapping):
        raise ValueError("quitting_data.payoffs: must be an object mapping masks to payoff vectors")

    max_mask = (1 << players) - 1
    mask_payoffs: dict[int, list[Fraction]] = {}
    for mask in range(1, max_mask + 1):
        key = str(mask)
        if key not in raw_payoffs:
            raise ValueError(f"quitting_data.payoffs: missing nonzero mask {key!r}")
        raw_vec = raw_payoffs[key]
        if not isinstance(raw_vec, list) or len(raw_vec) != players:
            raise ValueError(
                f"quitting_data.payoffs[{key!r}]: expected list of length {players}"
            )
        mask_payoffs[mask] = [
            parse_rational(v, field=f"payoffs[{key!r}][{i}]") for i, v in enumerate(raw_vec)
        ]

    all_values = list(continuation)
    for vec in mask_payoffs.values():
        all_values.extend(vec)
    max_abs = max((abs(v) for v in all_values), default=Fraction(0))
    payoff_bound = max_abs if max_abs > 0 else Fraction(1)
    scale_factor = Fraction(1) / payoff_bound

    states: list[dict[str, Any]] = [{"id": "play", "absorbing": False}]
    actions_per_state: dict[str, list[list[str]]] = {
        "play": [["continue", "quit"] for _ in range(players)]
    }
    transitions: dict[str, dict[str, dict[str, str]]] = {"play": {}}
    payoffs: dict[str, dict[str, list[str]]] = {"play": {}}

    for mask in range(1, max_mask + 1):
        abs_id = f"abs_{mask}"
        states.append({"id": abs_id, "absorbing": True})
        actions_per_state[abs_id] = [["stay"] for _ in range(players)]
        stay_key = _profile_key(["stay"] * players)
        transitions[abs_id] = {stay_key: {abs_id: "1"}}
        payoffs[abs_id] = {stay_key: [rational_text(v) for v in mask_payoffs[mask]]}

    for combo in product(("continue", "quit"), repeat=players):
        mask = sum((1 << i) for i, act in enumerate(combo) if act == "quit")
        pkey = _profile_key(combo)
        if mask == 0:
            transitions["play"][pkey] = {"play": "1"}
            payoffs["play"][pkey] = [rational_text(v) for v in continuation]
        else:
            abs_id = f"abs_{mask}"
            transitions["play"][pkey] = {abs_id: "1"}
            payoffs["play"][pkey] = [rational_text(v) for v in mask_payoffs[mask]]

    result: dict[str, Any] = {
        "schema": SCHEMA_ID,
        "initial_state": "play",
        "players": players,
        "states": states,
        "actions_per_state": actions_per_state,
        "transitions": transitions,
        "payoffs": payoffs,
        "payoff_bound": rational_text(payoff_bound),
        "scale_factor": rational_text(scale_factor),
    }
    if isinstance(quitting_data.get("title"), str) and quitting_data["title"].strip():
        result["title"] = quitting_data["title"]
    if citation is not None:
        result["citation"] = dict(citation)

    validate_stochastic_game(result)
    return result


def rescale_to_unit_bound(sg_data: Mapping[str, Any]) -> dict[str, Any]:
    """Rescale all payoffs of a ``stochastic_game_v1`` document into ``[-1, 1]``.

    Multiplies every payoff exactly by ``scale_factor = 1 / payoff_bound`` using
    ``fractions.Fraction``, preserving all exact payoff ratios. Returns a new
    validated document with ``payoff_bound == "1"`` and ``scale_factor == "1"``.
    """
    validate_stochastic_game(sg_data)
    factor = _parse_rational_str(sg_data["scale_factor"], field="scale_factor")

    rescaled: dict[str, Any] = deepcopy(dict(sg_data))
    new_payoffs: dict[str, dict[str, list[str]]] = {}
    for state_id, state_payoffs in rescaled["payoffs"].items():
        new_payoffs[state_id] = {}
        for profile_key, vec in state_payoffs.items():
            new_payoffs[state_id][profile_key] = [
                rational_text(_parse_rational_str(entry, field="payoff") * factor)
                for entry in vec
            ]
    rescaled["payoffs"] = new_payoffs
    rescaled["payoff_bound"] = "1"
    rescaled["scale_factor"] = "1"

    validate_stochastic_game(rescaled)
    return rescaled
