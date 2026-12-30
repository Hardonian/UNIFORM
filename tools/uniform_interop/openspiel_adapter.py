"""OpenSpiel / MARL interop adapter for finite Markov & P4 multi-state non-absorbing games.

Features:
  - Translates finite multi-state stochastic games (states, per-state player action menus,
    exact rational transition matrices, stage rewards) into ``uniform-cert-v1``
    ``multi_state_non_absorbing`` game IR.
  - Enforces an explicit ``1 / lambda`` scaling guard between unnormalized discounted sums
    ``sum_{t>=0} gamma^t r_t`` (standard in RL/OpenSpiel) and UNIFORM's Abel-normalized
    payoffs ``lambda * sum_{t>=0} (1 - lambda)^t r_t`` where ``lambda = 1 - gamma``.
  - Supports explicit P2 ``pathwise_liminf_limsup_spe`` payoff semantics tagging.
  - Keeps ``pyspiel`` strictly optional via structural ``Protocol`` interfaces so CPU tests
    run cleanly with zero C++ builds.
"""

from __future__ import annotations

import itertools
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Protocol, runtime_checkable

from tools.uniform_cert.numbers import encode_rational

VALID_SEMANTICS_TAGS = frozenset(
    {"expected_average", "discounted_normalized", "pathwise_liminf_limsup_spe"}
)


class DiscountScalingGuardError(ValueError):
    """Raised when an unnormalized RL/OpenSpiel discount convention risks silent 1/lambda drift."""


@dataclass(frozen=True)
class MarkovGameSpec:
    """Exact-rational specification of a finite P4 multi-state non-absorbing stochastic game."""

    players: int
    states: tuple[str, ...]
    state_actions: Mapping[str, Sequence[Sequence[str]]]
    transitions: Mapping[str, Mapping[tuple[int, ...], Mapping[str, Fraction]]]
    stage_rewards: Mapping[str, Mapping[tuple[int, ...], Sequence[Fraction]]]
    player_names: tuple[str, ...] | None = None
    discount_mode: str = (
        "lambda_normalized"  # or unnormalized_gamma / average_undiscounted / pathwise
    )
    discount_param: Fraction | None = (
        None  # lambda if lambda_normalized; gamma if unnormalized_gamma
    )
    payoff_semantics: str = "discounted_normalized"
    title: str = "Multi-State Stochastic Game"


def rescale_unnormalized_values(
    unnormalized_values: Mapping[str, Sequence[Fraction]],
    *,
    gamma: Fraction,
) -> dict[str, list[Fraction]]:
    """Explicitly convert unnormalized ``sum gamma^t r_t`` values to ``lambda``-normalized values.

    Uses exact factor ``lambda = 1 - gamma`` so ``V_norm = (1 - gamma) * V_unnorm``.
    """
    if not isinstance(gamma, Fraction) or gamma <= Fraction(0) or gamma >= Fraction(1):
        raise DiscountScalingGuardError(f"gamma must be an exact Fraction in (0, 1), got {gamma!r}")
    lam = Fraction(1) - gamma
    return {state: [lam * Fraction(v) for v in vec] for state, vec in unnormalized_values.items()}


def check_non_absorbing_cycles(spec: MarkovGameSpec) -> bool:
    """Return True iff the multi-state Markov spec has a non-trivial cycle across >= 2 states."""
    if len(spec.states) < 2:
        return False
    adj: dict[str, set[str]] = {s: set() for s in spec.states}
    for s in spec.states:
        t_map = spec.transitions.get(s, {})
        for dist in t_map.values():
            for nxt, prob in dist.items():
                if nxt != s and Fraction(prob) > 0:
                    adj[s].add(nxt)
    state_mark: dict[str, int] = {s: 0 for s in spec.states}

    def dfs(u: str) -> bool:
        state_mark[u] = 1
        for v in adj[u]:
            if state_mark[v] == 1:
                return True
            if state_mark[v] == 0 and dfs(v):
                return True
        state_mark[u] = 2
        return False

    return any(state_mark[s] == 0 and dfs(s) for s in spec.states)


def verify_discount_scaling_invariance(
    spec: MarkovGameSpec,
    state_strategies: Mapping[str, Sequence[Sequence[Fraction]]],
    *,
    gamma: Fraction,
) -> tuple[dict[str, list[Fraction]], dict[str, list[Fraction]]]:
    """Verify exact ``1/lambda`` invariance: ``V_norm == (1 - gamma) * V_unnorm``."""
    from tools.uniform_cert.numbers import ExactNumber
    from tools.uniform_cert.verifier import _solve_linear_exact

    if not isinstance(gamma, Fraction) or gamma <= Fraction(0) or gamma >= Fraction(1):
        raise DiscountScalingGuardError(f"gamma must be an exact Fraction in (0, 1), got {gamma!r}")
    lam = Fraction(1) - gamma
    s_list = list(spec.states)
    s_idx = {s: idx for idx, s in enumerate(s_list)}
    s_count = len(s_list)
    n = spec.players

    p_mat: list[list[ExactNumber]] = [[Fraction(0)] * s_count for _ in range(s_count)]
    r_pl: list[list[ExactNumber]] = [[Fraction(0)] * s_count for _ in range(n)]
    for si, s in enumerate(s_list):
        sizes = [len(a) for a in spec.state_actions[s]]
        for combo in itertools.product(*(range(sz) for sz in sizes)):
            prob = Fraction(1)
            for pl in range(n):
                prob *= Fraction(state_strategies[s][pl][combo[pl]])
            if prob == 0:
                continue
            for nxt, tp in spec.transitions[s][combo].items():
                p_mat[si][s_idx[nxt]] = p_mat[si][s_idx[nxt]] + prob * Fraction(tp)
            for pl in range(n):
                r_pl[pl][si] = r_pl[pl][si] + prob * Fraction(spec.stage_rewards[s][combo][pl])

    sys_mat: list[list[ExactNumber]] = [
        [(Fraction(1) if r == c else Fraction(0)) - gamma * p_mat[r][c] for c in range(s_count)]
        for r in range(s_count)
    ]
    v_unnorm: dict[str, list[Fraction]] = {s: [] for s in s_list}
    v_norm: dict[str, list[Fraction]] = {s: [] for s in s_list}
    for pl in range(n):
        sol_u = _solve_linear_exact(sys_mat, r_pl[pl])
        sol_n = _solve_linear_exact(sys_mat, [lam * x for x in r_pl[pl]])
        for si, s in enumerate(s_list):
            u_val = sol_u[si]
            n_val = sol_n[si]
            assert isinstance(u_val, Fraction) and isinstance(n_val, Fraction)
            if n_val != lam * u_val or u_val != (Fraction(1) / lam) * n_val:
                raise DiscountScalingGuardError("1/lambda exact scaling invariance violated")
            v_unnorm[s].append(u_val)
            v_norm[s].append(n_val)
    return v_unnorm, v_norm


def _validate_exact_fraction(value: Any, label: str) -> Fraction:
    if isinstance(value, float):
        raise DiscountScalingGuardError(
            f"floating-point value forbidden at {label}: {value!r}; supply exact Fraction/int"
        )
    if isinstance(value, bool):
        raise ValueError(f"boolean not allowed at {label}")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, str):
        if "." in value or "e" in value.lower():
            raise DiscountScalingGuardError(
                f"decimal/float string forbidden at {label}: {value!r}; use exact rational 'p/q'"
            )
        return Fraction(value)
    raise TypeError(f"unsupported numeric type at {label}: {type(value).__name__}")


def from_markov_spec(
    spec: MarkovGameSpec,
    *,
    allow_unnormalized_conversion: bool = False,
) -> tuple[dict[str, Any], str]:
    """Translate a :class:`MarkovGameSpec` into ``(game_definition, payoff_semantics)``.

    Explicit ``1/lambda`` scaling guard:
      - If ``spec.discount_mode == "unnormalized_gamma"`` and
        ``allow_unnormalized_conversion=False``, raises :class:`DiscountScalingGuardError`
        explaining the ``1 / (1 - gamma)`` scale factor.
      - If ``allow_unnormalized_conversion=True``, converts ``gamma`` to exact
        ``lambda = 1 - gamma`` and records ``scaling_factor = 1 / lambda`` in
        ``discount_convention`` so downstream verifiers know the exact relationship.
    """
    if spec.players < 1:
        raise ValueError("players must be >= 1")
    if not spec.states or len(set(spec.states)) != len(spec.states):
        raise ValueError("states must be non-empty and unique")
    if spec.payoff_semantics not in VALID_SEMANTICS_TAGS:
        raise ValueError(f"invalid payoff_semantics: {spec.payoff_semantics!r}")

    discount_convention: dict[str, Any]
    if spec.discount_mode == "unnormalized_gamma":
        if not allow_unnormalized_conversion:
            raise DiscountScalingGuardError(
                "1/lambda scaling guard triggered: OpenSpiel/MARL 'unnormalized_gamma' payoffs "
                "differ from UNIFORM's lambda-normalized payoffs by a factor of 1/(1 - gamma). "
                "Pass allow_unnormalized_conversion=True to explicitly convert "
                "gamma -> lambda = 1 - gamma."
            )
        if spec.discount_param is None:
            raise DiscountScalingGuardError("unnormalized_gamma requires discount_param=gamma")
        gamma = _validate_exact_fraction(spec.discount_param, "discount_param(gamma)")
        if gamma <= Fraction(0) or gamma >= Fraction(1):
            raise DiscountScalingGuardError(f"gamma must lie in (0, 1), got {gamma}")
        lam = Fraction(1) - gamma
        discount_convention = {
            "mode": "lambda_normalized",
            "lambda": encode_rational(lam),
            "scaling_factor": encode_rational(Fraction(1) / lam),
        }
    elif spec.discount_mode == "lambda_normalized":
        if spec.discount_param is None:
            raise DiscountScalingGuardError("lambda_normalized requires discount_param=lambda")
        lam = _validate_exact_fraction(spec.discount_param, "discount_param(lambda)")
        if lam <= Fraction(0) or lam >= Fraction(1):
            raise DiscountScalingGuardError(f"lambda must lie in (0, 1), got {lam}")
        discount_convention = {
            "mode": "lambda_normalized",
            "lambda": encode_rational(lam),
            "scaling_factor": encode_rational(Fraction(1)),
        }
    elif spec.discount_mode == "average_undiscounted":
        discount_convention = {"mode": "average_undiscounted"}
    elif spec.discount_mode == "pathwise_liminf_limsup":
        discount_convention = {"mode": "pathwise_liminf_limsup"}
    else:
        raise ValueError(f"unsupported discount_mode: {spec.discount_mode!r}")

    if spec.payoff_semantics == "pathwise_liminf_limsup_spe" and discount_convention[
        "mode"
    ] not in {
        "pathwise_liminf_limsup",
        "average_undiscounted",
    }:
        raise DiscountScalingGuardError(
            "pathwise_liminf_limsup_spe semantics requires average_undiscounted or "
            "pathwise_liminf_limsup discount_mode"
        )

    state_set = set(spec.states)
    encoded_actions: dict[str, list[list[str]]] = {}
    encoded_trans: dict[str, dict[str, dict[str, dict[str, str]]]] = {}
    encoded_rewards: dict[str, dict[str, list[dict[str, str]]]] = {}

    for s in spec.states:
        if s not in spec.state_actions:
            raise ValueError(f"missing state_actions for state '{s}'")
        p_acts = spec.state_actions[s]
        if len(p_acts) != spec.players:
            raise ValueError(f"state_actions['{s}'] length != {spec.players}")
        encoded_actions[s] = [[str(a) for a in acts] for acts in p_acts]
        sizes = [len(acts) for acts in p_acts]
        if any(sz < 1 for sz in sizes):
            raise ValueError(f"state '{s}' has empty action menu")

        t_for_s = spec.transitions.get(s)
        r_for_s = spec.stage_rewards.get(s)
        if t_for_s is None or r_for_s is None:
            raise ValueError(f"missing transitions or stage_rewards for state '{s}'")

        encoded_trans[s] = {}
        encoded_rewards[s] = {}
        for combo in itertools.product(*(range(sz) for sz in sizes)):
            if combo not in t_for_s or combo not in r_for_s:
                raise ValueError(f"state '{s}' missing transition or reward for {combo}")
            dist = t_for_s[combo]
            total = Fraction(0)
            enc_dist: dict[str, dict[str, str]] = {}
            for nxt, raw_p in dist.items():
                if nxt not in state_set:
                    raise ValueError(f"unknown next state '{nxt}' in transitions['{s}'][{combo}]")
                p_frac = _validate_exact_fraction(raw_p, f"transitions['{s}'][{combo}]['{nxt}']")
                if p_frac < Fraction(0) or p_frac > Fraction(1):
                    raise ValueError(f"transition prob out of [0, 1]: {p_frac}")
                total += p_frac
                enc_dist[nxt] = encode_rational(p_frac)
            if total != Fraction(1):
                raise ValueError(f"transitions['{s}'][{combo}] probabilities sum to {total} != 1")
            rew = r_for_s[combo]
            if len(rew) != spec.players:
                raise ValueError(f"stage_rewards['{s}'][{combo}] length != {spec.players}")
            enc_rew = [
                encode_rational(_validate_exact_fraction(v, f"stage_rewards['{s}'][{combo}][{i}]"))
                for i, v in enumerate(rew)
            ]
            key = ",".join(str(c) for c in combo)
            encoded_trans[s][key] = enc_dist
            encoded_rewards[s][key] = enc_rew

    names = (
        list(spec.player_names)
        if spec.player_names is not None
        else [f"P{i + 1}" for i in range(spec.players)]
    )
    game_def: dict[str, Any] = {
        "family": "multi_state_non_absorbing",
        "players": spec.players,
        "player_names": names,
        "states": list(spec.states),
        "state_actions": encoded_actions,
        "transitions": encoded_trans,
        "stage_rewards": encoded_rewards,
        "discount_convention": discount_convention,
        "metadata": {
            "source_adapter": "uniform_interop.openspiel_adapter",
            "title": spec.title,
            "frontier": "P4",
        },
    }
    return game_def, spec.payoff_semantics


# ---------------------------------------------------------------------------
# Optional pyspiel Protocol wrapper (zero C++ dependency for CPU tests)
# ---------------------------------------------------------------------------


@runtime_checkable
class OpenSpielStateProtocol(Protocol):
    """Minimal structural protocol matching a simultaneous-move OpenSpiel state."""

    def state_id(self) -> str: ...
    def legal_actions(self, player: int) -> Sequence[int]: ...
    def action_to_string(self, player: int, action: int) -> str: ...
    def transition_distribution(self, joint_action: Sequence[int]) -> Mapping[str, Fraction]: ...
    def exact_stage_rewards(self, joint_action: Sequence[int]) -> Sequence[Fraction]: ...


@runtime_checkable
class OpenSpielGameProtocol(Protocol):
    """Minimal structural protocol for an OpenSpiel-compatible multi-state stochastic game."""

    def num_players(self) -> int: ...
    def state_ids(self) -> Sequence[str]: ...
    def state_by_id(self, state_id: str) -> OpenSpielStateProtocol: ...
    def discount_mode(self) -> str: ...
    def discount_param(self) -> Fraction | None: ...


def from_pyspiel_game(
    game: OpenSpielGameProtocol,
    *,
    payoff_semantics: str = "discounted_normalized",
    allow_unnormalized_conversion: bool = False,
    title: str = "OpenSpiel Stochastic Game",
) -> tuple[dict[str, Any], str]:
    """Translate any object implementing :class:`OpenSpielGameProtocol` into UNIFORM IR.

    Works identically with real ``pyspiel`` wrappers or lightweight pure-Python mock
    objects in CPU-only CI environments.
    """
    n_players = int(game.num_players())
    states = tuple(str(s) for s in game.state_ids())
    state_actions: dict[str, list[list[str]]] = {}
    transitions: dict[str, dict[tuple[int, ...], Mapping[str, Fraction]]] = {}
    stage_rewards: dict[str, dict[tuple[int, ...], Sequence[Fraction]]] = {}

    for sid in states:
        st = game.state_by_id(sid)
        legal_per_player = [list(st.legal_actions(p)) for p in range(n_players)]
        state_actions[sid] = [
            [st.action_to_string(p, a) for a in legal_per_player[p]] for p in range(n_players)
        ]
        transitions[sid] = {}
        stage_rewards[sid] = {}
        for idx_combo in itertools.product(*(range(len(acts)) for acts in legal_per_player)):
            raw_joint = [legal_per_player[p][idx_combo[p]] for p in range(n_players)]
            transitions[sid][idx_combo] = st.transition_distribution(raw_joint)
            stage_rewards[sid][idx_combo] = st.exact_stage_rewards(raw_joint)

    spec = MarkovGameSpec(
        players=n_players,
        states=states,
        state_actions=state_actions,
        transitions=transitions,
        stage_rewards=stage_rewards,
        discount_mode=game.discount_mode(),
        discount_param=game.discount_param(),
        payoff_semantics=payoff_semantics,
        title=title,
    )
    return from_markov_spec(spec, allow_unnormalized_conversion=allow_unnormalized_conversion)
