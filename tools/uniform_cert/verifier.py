"""Standalone pure-Python exact verifier for ``uniform-cert-v1`` certificates.

Zero heavy dependencies (Python stdlib only: ``fractions``, ``hashlib``, ``itertools``, ``json``).
Independently recomputes game hashes, probability simplexes, Markov transitions, limiting
payoffs, unilateral deviation regrets, and P5 Sturm root isolation — rejecting floats,
tampered fields, non-canonical rationals, invalid probabilities, ambiguous Sturm intervals,
or regret exceeding ``epsilon``.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import re
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

from .numbers import (
    ExactNumber,
    NumberFormatError,
    decode_exact_number,
    exact_div,
    exact_max,
    exact_prod,
    exact_str,
    exact_sum,
    parse_canonical_rational,
    reject_floats,
)
from .signing import SignatureError, verify_certificate_signature
from .strict import unique, validate
from .witness import verify_witness

VALID_CERT_KINDS = frozenset(
    {"epsilon_equilibrium_witness", "exact_equilibrium_witness", "nonexistence_certificate"}
)
VALID_GAME_FAMILIES = frozenset(
    {"absorbing", "quitting", "cyclic", "stochastic_normal_form", "multi_state_non_absorbing"}
)
VALID_PAYOFF_SEMANTICS = frozenset(
    {"expected_average", "discounted_normalized", "pathwise_liminf_limsup_spe"}
)
VALID_VERIFICATION_STATUSES = frozenset({"LEAN_VERIFIED", "ORACLE_VERIFIED", "PROPOSED"})
VALID_AXIOM_GATE_STATUSES = frozenset(
    {"clean_standard_axioms_only", "oracle_only_unformalized", "proposed_unverified"}
)

MAX_CERT_BYTES = 2_000_000
MAX_JSON_DEPTH = 32
_CERT_ID_RE = re.compile(r"^[a-zA-Z0-9._:-]+$")

ALLOWED_TOP_KEYS = frozenset(
    {
        "schema_version",
        "certificate_id",
        "title",
        "certificate_kind",
        "game_family",
        "payoff_semantics",
        "game_definition",
        "game_hash_sha256",
        "value_vector",
        "strategy_profile",
        "epsilon",
        "max_unilateral_regret",
        "payoff_bound",
        "nonexistence_claim",
        "p2_bounds",
        "provenance",
        "signature",
    }
)
ALLOWED_GAME_DEF_KEYS = frozenset(
    {
        "family",
        "players",
        "player_names",
        "continuation",
        "payoffs",
        "absorbing_table",
        "actions",
        "payoff_tensor",
        "states",
        "state_actions",
        "transitions",
        "stage_rewards",
        "discount_convention",
        "metadata",
    }
)
ALLOWED_STRATEGY_KEYS = frozenset(
    {"kind", "period", "phases", "quit_probabilities", "mixed_strategies", "state_strategies"}
)
ALLOWED_PROVENANCE_KEYS = frozenset(
    {
        "verification_status",
        "axiom_gate_status",
        "lean_module",
        "lean_theorems",
        "uniform_git_commit",
        "lean_toolchain",
        "source_citation",
        "notes",
    }
)
ALLOWED_PAYOFF_BOUND_KEYS = frozenset({"raw_bound", "scale_factor", "rescaled_max_regret"})
ALLOWED_NONEXISTENCE_KEYS = frozenset({"excluded_class", "threshold_epsilon", "statement"})
ALLOWED_P2_BOUNDS_KEYS = frozenset({"liminf_lower", "limsup_upper"})
ALLOWED_SIGNATURE_KEYS = frozenset(
    {"algorithm", "public_key_b64", "signature_b64", "payload_sha256", "key_id"}
)


def _check_json_depth(obj: Any, *, max_depth: int = MAX_JSON_DEPTH, depth: int = 0) -> None:
    if depth >= max_depth and isinstance(obj, (Mapping, list, tuple)):
        raise CertificateError(f"JSON nesting depth exceeds maximum allowed ({max_depth})")
    if isinstance(obj, Mapping):
        for val in obj.values():
            _check_json_depth(val, max_depth=max_depth, depth=depth + 1)
    elif isinstance(obj, list | tuple):
        for val in obj:
            _check_json_depth(val, max_depth=max_depth, depth=depth + 1)


def _reject_extra_keys(obj: Mapping[str, Any], allowed: frozenset[str], label: str) -> list[str]:
    extra = sorted(set(obj.keys()) - allowed)
    if extra:
        return [f"{label}: unexpected keys forbidden by additionalProperties=false: {extra}"]
    return []


class CertificateError(ValueError):
    """Raised when a certificate fails structural or mathematical verification."""


@dataclass(frozen=True)
class VerificationResult:
    """Deterministic outcome of verifying a ``uniform-cert-v1`` document."""

    ok: bool
    certificate_id: str
    certificate_kind: str
    game_family: str
    payoff_semantics: str
    game_hash_sha256: str
    computed_max_regret: str | None = None
    declared_epsilon: str | None = None
    signature_verified: bool = False
    errors: tuple[str, ...] = field(default_factory=tuple)

    def _repr_html_(self) -> str:
        import html
        import json

        data = html.escape(json.dumps(self.to_dict(), indent=2, default=str))
        return f"<details open><summary>{type(self).__name__}</summary><pre>{data}</pre></details>"

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "status": "PASS" if self.ok else "FAIL",
            "certificate_id": self.certificate_id,
            "certificate_kind": self.certificate_kind,
            "game_family": self.game_family,
            "payoff_semantics": self.payoff_semantics,
            "game_hash_sha256": self.game_hash_sha256,
            "computed_max_regret": self.computed_max_regret,
            "declared_epsilon": self.declared_epsilon,
            "signature_verified": self.signature_verified,
            "errors": list(self.errors),
        }


def canonical_game_hash(game_definition: Mapping[str, Any]) -> str:
    """Compute the deterministic SHA-256 hex digest of a ``game_definition`` object."""
    encoded = json.dumps(
        game_definition,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


# ---------------------------------------------------------------------------
# Exact linear algebra over ExactNumber (Fraction | RealAlgebraicNumber)
# ---------------------------------------------------------------------------


def _solve_linear_exact(
    matrix: list[list[ExactNumber]],
    rhs: list[ExactNumber],
) -> list[ExactNumber]:
    """Exact Gaussian elimination with partial pivoting over ExactNumber."""
    n = len(rhs)
    if len(matrix) != n or any(len(row) != n for row in matrix):
        raise CertificateError("linear system must be square")
    aug: list[list[ExactNumber]] = [list(matrix[i]) + [rhs[i]] for i in range(n)]
    zero: ExactNumber = Fraction(0)

    for col in range(n):
        pivot_row: int | None = None
        for r in range(col, n):
            if aug[r][col] != zero:
                pivot_row = r
                break
        if pivot_row is None:
            raise CertificateError("singular linear system during exact Markov evaluation")
        if pivot_row != col:
            aug[col], aug[pivot_row] = aug[pivot_row], aug[col]
        pivot = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] = exact_div(aug[col][j], pivot)
        for r in range(n):
            if r == col:
                continue
            factor = aug[r][col]
            if factor == zero:
                continue
            for j in range(col, n + 1):
                aug[r][j] = aug[r][j] - factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _tarjan_sccs(n: int, edges: list[list[int]]) -> list[list[int]]:
    """Tarjan's strongly connected components on ``0..n-1``."""
    index = 0
    indices = [-1] * n
    lowlink = [0] * n
    on_stack = [False] * n
    stack: list[int] = []
    sccs: list[list[int]] = []

    def strongconnect(v: int) -> None:
        nonlocal index
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack[v] = True
        for w in edges[v]:
            if indices[w] == -1:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif on_stack[w]:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp: list[int] = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(sorted(comp))

    for v in range(n):
        if indices[v] == -1:
            strongconnect(v)
    return sccs


def _exact_markov_average_values(
    transition: list[list[ExactNumber]],
    rewards: list[ExactNumber],
) -> list[ExactNumber]:
    """Compute exact Cesàro limiting average reward ``g = P* r`` for any finite Markov chain.

    Decomposes the transition graph into recurrent (closed) SCCs and transient states:
      - Inside each closed SCC ``C``, solves the unique stationary distribution ``pi P_C = pi``,
        ``sum(pi) = 1`` and assigns every state in ``C`` the exact gain ``sum_s pi[s] * r[s]``.
      - For transient states ``T``, solves ``(I - P_TT) g_T = P_TR g_R`` exactly.
    """
    n = len(transition)
    zero: ExactNumber = Fraction(0)
    one: ExactNumber = Fraction(1)
    edges = [[j for j in range(n) if transition[i][j] > zero] for i in range(n)]
    sccs = _tarjan_sccs(n, edges)

    gains: list[ExactNumber | None] = [None] * n
    transient: list[int] = []

    for comp in sccs:
        comp_set = set(comp)
        is_closed = all(w in comp_set for v in comp for w in edges[v])
        if not is_closed:
            transient.extend(comp)
            continue
        k = len(comp)
        if k == 1:
            gains[comp[0]] = rewards[comp[0]]
            continue
        # Solve (P_C^T - I) pi = 0 with last equation replaced by sum(pi) = 1.
        mat: list[list[ExactNumber]] = [[zero for _ in range(k)] for _ in range(k)]
        rhs: list[ExactNumber] = [zero for _ in range(k)]
        for row_idx in range(k - 1):
            s_to = comp[row_idx]
            for col_idx in range(k):
                s_from = comp[col_idx]
                mat[row_idx][col_idx] = transition[s_from][s_to] - (
                    one if col_idx == row_idx else zero
                )
        for col_idx in range(k):
            mat[k - 1][col_idx] = one
        rhs[k - 1] = one
        pi = _solve_linear_exact(mat, rhs)
        comp_gain = exact_sum([pi[idx] * rewards[comp[idx]] for idx in range(k)])
        for s in comp:
            gains[s] = comp_gain

    if transient:
        transient.sort()
        t_len = len(transient)
        mat_t: list[list[ExactNumber]] = [[zero for _ in range(t_len)] for _ in range(t_len)]
        rhs_t: list[ExactNumber] = [zero for _ in range(t_len)]
        t_index = {s: idx for idx, s in enumerate(transient)}
        for r_idx, s in enumerate(transient):
            rhs_val: ExactNumber = zero
            for nxt in range(n):
                p = transition[s][nxt]
                if p == zero:
                    continue
                if nxt in t_index:
                    mat_t[r_idx][t_index[nxt]] = -p
                else:
                    nxt_gain = gains[nxt]
                    assert nxt_gain is not None
                    rhs_val = rhs_val + p * nxt_gain
            mat_t[r_idx][r_idx] = mat_t[r_idx][r_idx] + one
            rhs_t[r_idx] = rhs_val
        t_gains = _solve_linear_exact(mat_t, rhs_t)
        for idx, s in enumerate(transient):
            gains[s] = t_gains[idx]

    return [g for g in gains if g is not None]


# ---------------------------------------------------------------------------
# Game-family exact evaluators
# ---------------------------------------------------------------------------


def _check_prob_01(val: ExactNumber, label: str) -> None:
    if val < Fraction(0) or val > Fraction(1):
        raise CertificateError(f"{label} out of [0, 1]: {exact_str(val)}")


def _check_simplex(probs: Sequence[ExactNumber], label: str) -> None:
    if not probs:
        raise CertificateError(f"{label}: empty probability distribution")
    for idx, p in enumerate(probs):
        _check_prob_01(p, f"{label}[{idx}]")
    total = exact_sum(probs)
    if total != Fraction(1):
        raise CertificateError(f"{label}: probabilities sum to {exact_str(total)} != 1")


def _quitting_weight(q: Sequence[ExactNumber], mask: int) -> ExactNumber:
    one: ExactNumber = Fraction(1)
    factors: list[ExactNumber] = []
    for i, qi in enumerate(q):
        factors.append(qi if ((mask >> i) & 1) == 1 else (one - qi))
    return exact_prod(factors)


def _quitting_survival(q: Sequence[ExactNumber]) -> ExactNumber:
    one: ExactNumber = Fraction(1)
    return exact_prod([one - qi for qi in q])


def _quitting_stage_reward(
    n_players: int,
    payoffs: Mapping[int, list[Fraction]],
    q: Sequence[ExactNumber],
    player: int,
) -> ExactNumber:
    terms: list[ExactNumber] = []
    for mask in range(1, 1 << n_players):
        terms.append(_quitting_weight(q, mask) * payoffs[mask][player])
    return exact_sum(terms)


def _quitting_periodic_values(
    n_players: int,
    continuation: Sequence[Fraction],
    payoffs: Mapping[int, list[Fraction]],
    phases: Sequence[Sequence[ExactNumber]],
) -> list[list[ExactNumber]]:
    """Compute exact limiting values ``V[phase][player]`` for a period-``p`` quitting profile."""
    period = len(phases)
    survivals = [_quitting_survival(ph) for ph in phases]
    cycle_surv = exact_prod(survivals)
    one: ExactNumber = Fraction(1)
    if cycle_surv == one:
        return [[continuation[i] for i in range(n_players)] for _ in range(period)]
    denom = one - cycle_surv
    stage_rewards = [
        [_quitting_stage_reward(n_players, payoffs, phases[ph], i) for i in range(n_players)]
        for ph in range(period)
    ]
    values: list[list[ExactNumber]] = []
    for start in range(period):
        row: list[ExactNumber] = []
        for i in range(n_players):
            prefix_surv: ExactNumber = one
            cycle_rew: ExactNumber = Fraction(0)
            for offset in range(period):
                ph = (start + offset) % period
                cycle_rew = cycle_rew + prefix_surv * stage_rewards[ph][i]
                prefix_surv = prefix_surv * survivals[ph]
            row.append(exact_div(cycle_rew, denom))
        values.append(row)
    return values


def _verify_quitting_or_cyclic(
    game_def: Mapping[str, Any],
    profile: Mapping[str, Any],
    declared_values: Any,
) -> tuple[ExactNumber, list[list[ExactNumber]]]:
    n = int(game_def["players"])
    cont_raw = game_def.get("continuation")
    if not isinstance(cont_raw, list) or len(cont_raw) != n:
        raise CertificateError(
            "quitting/cyclic game requires continuation vector of length players"
        )
    continuation = [
        parse_canonical_rational(c, field=f"game_definition.continuation[{i}]")
        for i, c in enumerate(cont_raw)
    ]
    payoffs_raw = game_def.get("payoffs")
    if not isinstance(payoffs_raw, Mapping):
        raise CertificateError("quitting/cyclic game requires payoffs table")
    payoffs: dict[int, list[Fraction]] = {}
    for mask in range(1, 1 << n):
        key = str(mask)
        if key not in payoffs_raw:
            raise CertificateError(f"missing quitting payoff mask '{key}'")
        vec = payoffs_raw[key]
        if not isinstance(vec, list) or len(vec) != n:
            raise CertificateError(f"payoffs['{key}'] must have length {n}")
        payoffs[mask] = [
            parse_canonical_rational(v, field=f"game_definition.payoffs['{key}'][{i}]")
            for i, v in enumerate(vec)
        ]

    if profile.get("kind") != "periodic_quitting":
        raise CertificateError(
            "quitting/cyclic witness requires strategy_profile.kind='periodic_quitting'"
        )
    raw_phases = profile.get("phases")
    period = profile.get("period")
    if not isinstance(raw_phases, list) or not raw_phases:
        raise CertificateError("periodic_quitting profile requires non-empty phases")
    if period is not None and period != len(raw_phases):
        raise CertificateError(f"strategy_profile.period={period} != len(phases)={len(raw_phases)}")
    phases: list[list[ExactNumber]] = []
    for ph_idx, ph in enumerate(raw_phases):
        if not isinstance(ph, list) or len(ph) != n:
            raise CertificateError(f"phases[{ph_idx}] must have length {n}")
        row = [
            decode_exact_number(val, field=f"strategy_profile.phases[{ph_idx}][{i}]")
            for i, val in enumerate(ph)
        ]
        for i, val in enumerate(row):
            _check_prob_01(val, f"strategy_profile.phases[{ph_idx}][{i}]")
        phases.append(row)

    p = len(phases)
    values = _quitting_periodic_values(n, continuation, payoffs, phases)

    # Check declared value_vector
    if isinstance(declared_values, list):
        if len(declared_values) != n:
            raise CertificateError(f"value_vector length {len(declared_values)} != {n}")
        for i, raw_v in enumerate(declared_values):
            dec = decode_exact_number(raw_v, field=f"value_vector[{i}]")
            if dec != values[0][i]:
                raise CertificateError(
                    f"value_vector[{i}] mismatch: declared {exact_str(dec)} "
                    f"!= computed {exact_str(values[0][i])}"
                )
    elif isinstance(declared_values, Mapping):
        for ph_idx in range(p):
            key = f"phase_{ph_idx}"
            if key not in declared_values:
                raise CertificateError(f"value_vector missing key '{key}'")
            vec = declared_values[key]
            if not isinstance(vec, list) or len(vec) != n:
                raise CertificateError(f"value_vector['{key}'] must have length {n}")
            for i, raw_v in enumerate(vec):
                dec = decode_exact_number(raw_v, field=f"value_vector['{key}'][{i}]")
                if dec != values[ph_idx][i]:
                    raise CertificateError(
                        f"value_vector['{key}'][{i}] mismatch: declared {exact_str(dec)} "
                        f"!= computed {exact_str(values[ph_idx][i])}"
                    )
    else:
        raise CertificateError("witness certificate requires value_vector")

    # Compute exact max unilateral pure period-p regret across all phases & players
    regrets: list[ExactNumber] = [Fraction(0)]
    for i in range(n):
        for dev_bits in itertools.product((False, True), repeat=p):
            dev_phases: list[list[ExactNumber]] = []
            for ph_idx in range(p):
                row = list(phases[ph_idx])
                row[i] = Fraction(1) if dev_bits[ph_idx] else Fraction(0)
                dev_phases.append(row)
            dev_vals = _quitting_periodic_values(n, continuation, payoffs, dev_phases)
            for ph_idx in range(p):
                reg = dev_vals[ph_idx][i] - values[ph_idx][i]
                if reg > Fraction(0):
                    regrets.append(reg)

    return exact_max(regrets), values


def _verify_absorbing(
    game_def: Mapping[str, Any],
    profile: Mapping[str, Any],
    declared_values: Any,
) -> tuple[ExactNumber, list[ExactNumber]]:
    n = int(game_def["players"])
    table = game_def.get("absorbing_table")
    if not isinstance(table, Mapping):
        raise CertificateError("absorbing game requires game_definition.absorbing_table")
    exit_prob_raw = table.get("exit_prob")
    exit_payoff_raw = table.get("exit_payoff")
    live_payoff_raw = table.get("live_payoff")
    if not (
        isinstance(exit_prob_raw, Mapping)
        and isinstance(exit_payoff_raw, Mapping)
        and isinstance(live_payoff_raw, Mapping)
    ):
        raise CertificateError("absorbing_table requires exit_prob, exit_payoff, live_payoff maps")

    exit_prob: dict[int, Fraction] = {}
    exit_payoff: dict[int, list[Fraction]] = {}
    live_payoff: dict[int, list[Fraction]] = {}
    for mask in range(1 << n):
        key = str(mask)
        if key not in exit_prob_raw or key not in exit_payoff_raw or key not in live_payoff_raw:
            raise CertificateError(f"absorbing_table missing mask '{key}'")
        ep = parse_canonical_rational(
            exit_prob_raw[key], field=f"absorbing_table.exit_prob['{key}']"
        )
        _check_prob_01(ep, f"absorbing_table.exit_prob['{key}']")
        exit_prob[mask] = ep
        epay = exit_payoff_raw[key]
        lpay = live_payoff_raw[key]
        if not isinstance(epay, list) or len(epay) != n:
            raise CertificateError(f"absorbing_table.exit_payoff['{key}'] must have length {n}")
        if not isinstance(lpay, list) or len(lpay) != n:
            raise CertificateError(f"absorbing_table.live_payoff['{key}'] must have length {n}")
        exit_payoff[mask] = [
            parse_canonical_rational(v, field=f"absorbing_table.exit_payoff['{key}'][{i}]")
            for i, v in enumerate(epay)
        ]
        live_payoff[mask] = [
            parse_canonical_rational(v, field=f"absorbing_table.live_payoff['{key}'][{i}]")
            for i, v in enumerate(lpay)
        ]

    if profile.get("kind") != "stationary_absorbing":
        raise CertificateError(
            "absorbing witness requires strategy_profile.kind='stationary_absorbing'"
        )
    raw_q = profile.get("quit_probabilities")
    if not isinstance(raw_q, list) or len(raw_q) != n:
        raise CertificateError(f"quit_probabilities must have length {n}")
    q = [
        decode_exact_number(v, field=f"strategy_profile.quit_probabilities[{i}]")
        for i, v in enumerate(raw_q)
    ]
    for i, qi in enumerate(q):
        _check_prob_01(qi, f"strategy_profile.quit_probabilities[{i}]")

    def abs_values(probs: Sequence[ExactNumber]) -> list[ExactNumber]:
        hazard = exact_sum([_quitting_weight(probs, m) * exit_prob[m] for m in range(1 << n)])
        out: list[ExactNumber] = []
        for i in range(n):
            if hazard == Fraction(0):
                out.append(
                    exact_sum(
                        [_quitting_weight(probs, m) * live_payoff[m][i] for m in range(1 << n)]
                    )
                )
            else:
                rew = exact_sum(
                    [
                        _quitting_weight(probs, m) * exit_prob[m] * exit_payoff[m][i]
                        for m in range(1 << n)
                    ]
                )
                out.append(exact_div(rew, hazard))
        return out

    vals = abs_values(q)
    if not isinstance(declared_values, list) or len(declared_values) != n:
        raise CertificateError(f"absorbing value_vector must be list of length {n}")
    for i, raw_v in enumerate(declared_values):
        dec = decode_exact_number(raw_v, field=f"value_vector[{i}]")
        if dec != vals[i]:
            raise CertificateError(
                f"value_vector[{i}] mismatch: declared {exact_str(dec)} "
                f"!= computed {exact_str(vals[i])}"
            )

    regrets: list[ExactNumber] = [Fraction(0)]
    for i in range(n):
        for act in (Fraction(0), Fraction(1)):
            dev = list(q)
            dev[i] = act
            dev_val = abs_values(dev)[i]
            if dev_val - vals[i] > Fraction(0):
                regrets.append(dev_val - vals[i])
    return exact_max(regrets), vals


def _verify_normal_form(
    game_def: Mapping[str, Any],
    profile: Mapping[str, Any],
    declared_values: Any,
) -> tuple[ExactNumber, list[ExactNumber]]:
    n = int(game_def["players"])
    actions = game_def.get("actions")
    payoff_tensor = game_def.get("payoff_tensor")
    if not isinstance(actions, list) or len(actions) != n:
        raise CertificateError(f"stochastic_normal_form requires actions list of length {n}")
    action_sizes = [len(a) for a in actions]
    if any(sz < 1 for sz in action_sizes):
        raise CertificateError("every player must have at least one action")
    if not isinstance(payoff_tensor, Mapping):
        raise CertificateError("stochastic_normal_form requires payoff_tensor")

    parsed_tensor: dict[tuple[int, ...], list[Fraction]] = {}
    for combo in itertools.product(*(range(sz) for sz in action_sizes)):
        key = ",".join(str(c) for c in combo)
        if key not in payoff_tensor:
            raise CertificateError(f"payoff_tensor missing joint action '{key}'")
        vec = payoff_tensor[key]
        if not isinstance(vec, list) or len(vec) != n:
            raise CertificateError(f"payoff_tensor['{key}'] must have length {n}")
        parsed_tensor[combo] = [
            parse_canonical_rational(v, field=f"payoff_tensor['{key}'][{i}]")
            for i, v in enumerate(vec)
        ]

    if profile.get("kind") != "mixed_normal_form":
        raise CertificateError(
            "stochastic_normal_form witness requires strategy_profile.kind='mixed_normal_form'"
        )
    raw_mix = profile.get("mixed_strategies")
    if not isinstance(raw_mix, list) or len(raw_mix) != n:
        raise CertificateError(f"mixed_strategies must have length {n}")
    mixed: list[list[ExactNumber]] = []
    for i, dist in enumerate(raw_mix):
        if not isinstance(dist, list) or len(dist) != action_sizes[i]:
            raise CertificateError(f"mixed_strategies[{i}] length != {action_sizes[i]}")
        row = [
            decode_exact_number(v, field=f"strategy_profile.mixed_strategies[{i}][{a}]")
            for a, v in enumerate(dist)
        ]
        _check_simplex(row, f"strategy_profile.mixed_strategies[{i}]")
        mixed.append(row)

    def expected_payoffs(strats: Sequence[Sequence[ExactNumber]]) -> list[ExactNumber]:
        totals: list[ExactNumber] = [Fraction(0) for _ in range(n)]
        for combo, pay in parsed_tensor.items():
            prob = exact_prod([strats[i][combo[i]] for i in range(n)])
            if prob == Fraction(0):
                continue
            for i in range(n):
                totals[i] = totals[i] + prob * pay[i]
        return totals

    vals = expected_payoffs(mixed)
    if not isinstance(declared_values, list) or len(declared_values) != n:
        raise CertificateError(f"normal-form value_vector must be list of length {n}")
    for i, raw_v in enumerate(declared_values):
        dec = decode_exact_number(raw_v, field=f"value_vector[{i}]")
        if dec != vals[i]:
            raise CertificateError(
                f"value_vector[{i}] mismatch: declared {exact_str(dec)} "
                f"!= computed {exact_str(vals[i])}"
            )

    regrets: list[ExactNumber] = [Fraction(0)]
    for i in range(n):
        for pure_act in range(action_sizes[i]):
            dev = list(mixed)
            pure_dist: list[ExactNumber] = [
                Fraction(1) if a == pure_act else Fraction(0) for a in range(action_sizes[i])
            ]
            dev[i] = pure_dist
            dev_val = expected_payoffs(dev)[i]
            if dev_val - vals[i] > Fraction(0):
                regrets.append(dev_val - vals[i])
    return exact_max(regrets), vals


def _verify_multi_state(
    game_def: Mapping[str, Any],
    profile: Mapping[str, Any],
    declared_values: Any,
    payoff_semantics: str,
) -> tuple[ExactNumber, dict[str, list[ExactNumber]]]:
    """Exact P4 multi-state non-absorbing Markov / stochastic game evaluator."""
    n = int(game_def["players"])
    states = game_def.get("states")
    state_actions = game_def.get("state_actions")
    transitions = game_def.get("transitions")
    stage_rewards = game_def.get("stage_rewards")
    if not isinstance(states, list) or not states or len(set(states)) != len(states):
        raise CertificateError("multi_state_non_absorbing requires non-empty unique states list")
    if not (
        isinstance(state_actions, Mapping)
        and isinstance(transitions, Mapping)
        and isinstance(stage_rewards, Mapping)
    ):
        raise CertificateError(
            "multi_state_non_absorbing requires state_actions, transitions, and stage_rewards"
        )

    state_idx = {s: idx for idx, s in enumerate(states)}
    s_count = len(states)
    action_sizes: dict[str, list[int]] = {}
    parsed_trans: dict[str, dict[tuple[int, ...], list[Fraction]]] = {}
    parsed_rew: dict[str, dict[tuple[int, ...], list[Fraction]]] = {}

    for s in states:
        sa = state_actions.get(s)
        if not isinstance(sa, list) or len(sa) != n:
            raise CertificateError(f"state_actions['{s}'] must have length {n}")
        sizes = [len(a) for a in sa]
        if any(sz < 1 for sz in sizes):
            raise CertificateError(f"state '{s}' has player with empty action list")
        action_sizes[s] = sizes
        t_map = transitions.get(s)
        r_map = stage_rewards.get(s)
        if not isinstance(t_map, Mapping) or not isinstance(r_map, Mapping):
            raise CertificateError(f"missing transitions or stage_rewards for state '{s}'")
        parsed_trans[s] = {}
        parsed_rew[s] = {}
        for combo in itertools.product(*(range(sz) for sz in sizes)):
            key = ",".join(str(c) for c in combo)
            if key not in t_map or key not in r_map:
                raise CertificateError(f"state '{s}' missing transition or reward for '{key}'")
            dist_raw = t_map[key]
            if not isinstance(dist_raw, Mapping):
                raise CertificateError(f"transitions['{s}']['{key}'] must be state->prob map")
            row_p = [Fraction(0)] * s_count
            for nxt_s, raw_p in dist_raw.items():
                if nxt_s not in state_idx:
                    raise CertificateError(
                        f"unknown next state '{nxt_s}' in transitions['{s}']['{key}']"
                    )
                row_p[state_idx[nxt_s]] = parse_canonical_rational(
                    raw_p, field=f"transitions['{s}']['{key}']['{nxt_s}']"
                )
            _check_simplex(row_p, f"transitions['{s}']['{key}']")
            parsed_trans[s][combo] = row_p
            rew_raw = r_map[key]
            if not isinstance(rew_raw, list) or len(rew_raw) != n:
                raise CertificateError(f"stage_rewards['{s}']['{key}'] must have length {n}")
            parsed_rew[s][combo] = [
                parse_canonical_rational(v, field=f"stage_rewards['{s}']['{key}'][{i}]")
                for i, v in enumerate(rew_raw)
            ]

    if profile.get("kind") != "stationary_markov":
        raise CertificateError(
            "multi_state_non_absorbing witness requires strategy_profile.kind='stationary_markov'"
        )
    for pl in range(n):
        count = 1
        for state in states:
            count *= action_sizes[state][pl]
            if count > 65536:
                raise CertificateError("policy search limit")
    raw_strats = profile.get("state_strategies")
    if not isinstance(raw_strats, Mapping):
        raise CertificateError("stationary_markov requires state_strategies map")
    strats: dict[str, list[list[ExactNumber]]] = {}
    for s in states:
        if s not in raw_strats:
            raise CertificateError(f"state_strategies missing state '{s}'")
        s_strat = raw_strats[s]
        if not isinstance(s_strat, list) or len(s_strat) != n:
            raise CertificateError(f"state_strategies['{s}'] must have length {n}")
        parsed_s: list[list[ExactNumber]] = []
        for i, dist in enumerate(s_strat):
            if not isinstance(dist, list) or len(dist) != action_sizes[s][i]:
                raise CertificateError(f"state_strategies['{s}'][{i}] length mismatch")
            row = [
                decode_exact_number(v, field=f"state_strategies['{s}'][{i}][{a}]")
                for a, v in enumerate(dist)
            ]
            _check_simplex(row, f"state_strategies['{s}'][{i}]")
            parsed_s.append(row)
        strats[s] = parsed_s

    discount_conv = game_def.get("discount_convention") or {}
    mode = discount_conv.get("mode")
    if payoff_semantics == "discounted_normalized":
        if mode != "lambda_normalized":
            raise CertificateError(
                "discounted_normalized multi-state game requires "
                "discount_convention.mode='lambda_normalized'"
            )
        lam = parse_canonical_rational(
            discount_conv.get("lambda"), field="game_definition.discount_convention.lambda"
        )
        if "scaling_factor" in discount_conv:
            scale = parse_canonical_rational(discount_conv["scaling_factor"])
            if scale != 1 and scale * lam != 1:
                raise CertificateError("discount scaling mismatch")
        if lam <= Fraction(0) or lam >= Fraction(1):
            raise CertificateError(f"discount lambda must lie in (0, 1), got {lam}")
    else:
        lam = None

    def eval_profile(
        st_map: Mapping[str, list[list[ExactNumber]]],
    ) -> dict[str, list[ExactNumber]]:
        p_mat: list[list[ExactNumber]] = [
            [Fraction(0) for _ in range(s_count)] for _ in range(s_count)
        ]
        r_by_player: list[list[ExactNumber]] = [
            [Fraction(0) for _ in range(s_count)] for _ in range(n)
        ]
        for s_i, s in enumerate(states):
            for combo, t_row in parsed_trans[s].items():
                prob = exact_prod([st_map[s][pl][combo[pl]] for pl in range(n)])
                if prob == Fraction(0):
                    continue
                for nxt_i in range(s_count):
                    if t_row[nxt_i] != 0:
                        p_mat[s_i][nxt_i] = p_mat[s_i][nxt_i] + prob * t_row[nxt_i]
                for pl in range(n):
                    r_by_player[pl][s_i] = r_by_player[pl][s_i] + prob * parsed_rew[s][combo][pl]

        vals_by_player: list[list[ExactNumber]] = []
        if lam is not None:
            beta = Fraction(1) - lam
            sys_mat: list[list[ExactNumber]] = [
                [
                    (Fraction(1) if r == c else Fraction(0)) - beta * p_mat[r][c]
                    for c in range(s_count)
                ]
                for r in range(s_count)
            ]
            for pl in range(n):
                rhs = [lam * r_by_player[pl][s_i] for s_i in range(s_count)]
                vals_by_player.append(_solve_linear_exact(sys_mat, rhs))
        else:
            for pl in range(n):
                vals_by_player.append(_exact_markov_average_values(p_mat, r_by_player[pl]))
        return {states[s_i]: [vals_by_player[pl][s_i] for pl in range(n)] for s_i in range(s_count)}

    base_vals = eval_profile(strats)
    if not isinstance(declared_values, Mapping):
        raise CertificateError(
            "multi_state_non_absorbing value_vector must be a state->payoff-list object"
        )
    for s in states:
        if s not in declared_values:
            raise CertificateError(f"value_vector missing state '{s}'")
        vec = declared_values[s]
        if not isinstance(vec, list) or len(vec) != n:
            raise CertificateError(f"value_vector['{s}'] must have length {n}")
        for i, raw_v in enumerate(vec):
            dec = decode_exact_number(raw_v, field=f"value_vector['{s}'][{i}]")
            if dec != base_vals[s][i]:
                raise CertificateError(
                    f"value_vector['{s}'][{i}] mismatch: declared {exact_str(dec)} "
                    f"!= computed {exact_str(base_vals[s][i])}"
                )

    # Exact unilateral pure stationary Markov deviations across all states
    regrets: list[ExactNumber] = [Fraction(0)]
    for pl in range(n):
        per_state_choices = [range(action_sizes[s][pl]) for s in states]
        for policy in itertools.product(*per_state_choices):
            dev_map: dict[str, list[list[ExactNumber]]] = {}
            for s_i, s in enumerate(states):
                s_rows = list(strats[s])
                s_rows[pl] = [
                    Fraction(1) if a == policy[s_i] else Fraction(0)
                    for a in range(action_sizes[s][pl])
                ]
                dev_map[s] = s_rows
            dev_vals = eval_profile(dev_map)
            for s in states:
                diff = dev_vals[s][pl] - base_vals[s][pl]
                if diff > Fraction(0):
                    regrets.append(diff)
    return exact_max(regrets), base_vals


# ---------------------------------------------------------------------------
# Top-level certificate verification
# ---------------------------------------------------------------------------


def verify_certificate(
    cert: Mapping[str, Any],
    *,
    require_signature: bool = False,
) -> VerificationResult:
    """Independently verify a ``uniform-cert-v1`` certificate dict."""
    cert_id = str(cert.get("certificate_id", "<missing>"))
    cert_kind = str(cert.get("certificate_kind", "<missing>"))
    game_family = str(cert.get("game_family", "<missing>"))
    payoff_semantics = str(cert.get("payoff_semantics", "<missing>"))
    declared_hash = str(cert.get("game_hash_sha256", ""))
    errors: list[str] = []
    computed_regret_str: str | None = None
    declared_eps_str: str | None = None
    sig_verified = False

    try:
        _check_json_depth(cert)
        reject_floats(cert)
        validate(cert)
        verify_witness(dict(cert))
        game = cert["game_definition"]
        if game["players"] > 128 or len(game.get("states", [])) > 128:
            raise CertificateError("game size exceeds verification limit")
        profile = cert.get("strategy_profile") or {}
        if len(profile.get("phases", [])) > 16:
            raise CertificateError("period exceeds verification limit")
        if cert_kind == "nonexistence_certificate" and "p2_bounds" in cert:
            raise CertificateError("P2 requires values")
        if (
            payoff_semantics != "discounted_normalized"
            and game.get("discount_convention", {}).get("mode") == "lambda_normalized"
        ):
            raise CertificateError("incompatible normalized discount")
    except (ValueError, TypeError, RecursionError, KeyError, IndexError, ArithmeticError) as exc:
        return VerificationResult(
            ok=False,
            certificate_id=cert_id,
            certificate_kind=cert_kind,
            game_family=game_family,
            payoff_semantics=payoff_semantics,
            game_hash_sha256=declared_hash,
            errors=(str(exc),),
        )

    errors.extend(_reject_extra_keys(cert, ALLOWED_TOP_KEYS, "certificate"))
    if not isinstance(cert.get("certificate_id"), str) or not _CERT_ID_RE.match(
        str(cert.get("certificate_id"))
    ):
        errors.append(f"invalid certificate_id format: {cert.get('certificate_id')!r}")

    if cert.get("schema_version") != "uniform-cert-v1":
        errors.append(f"invalid schema_version: {cert.get('schema_version')!r}")
    if cert_kind not in VALID_CERT_KINDS:
        errors.append(f"invalid certificate_kind: {cert_kind!r}")
    if game_family not in VALID_GAME_FAMILIES:
        errors.append(f"invalid game_family: {game_family!r}")
    if payoff_semantics not in VALID_PAYOFF_SEMANTICS:
        errors.append(f"invalid payoff_semantics: {payoff_semantics!r}")

    game_def = cert.get("game_definition")
    if not isinstance(game_def, Mapping):
        errors.append("missing or invalid game_definition object")
    else:
        errors.extend(_reject_extra_keys(game_def, ALLOWED_GAME_DEF_KEYS, "game_definition"))
        if game_def.get("family") != game_family:
            errors.append(
                f"game_definition.family ({game_def.get('family')!r}) "
                f"!= game_family ({game_family!r})"
            )
        if payoff_semantics == "pathwise_liminf_limsup_spe":
            dconv = game_def.get("discount_convention")
            if isinstance(dconv, Mapping) and dconv.get("mode") == "lambda_normalized":
                errors.append(
                    "pathwise_liminf_limsup_spe semantics incompatible with "
                    "discount_convention.mode='lambda_normalized'"
                )
        actual_hash = canonical_game_hash(game_def)
        if declared_hash != actual_hash:
            errors.append(
                f"game_hash_sha256 mismatch: declared {declared_hash!r} != computed {actual_hash!r}"
            )

    # Provenance checks
    prov = cert.get("provenance")
    if not isinstance(prov, Mapping):
        errors.append("missing or invalid provenance object")
    else:
        errors.extend(_reject_extra_keys(prov, ALLOWED_PROVENANCE_KEYS, "provenance"))
        if prov.get("verification_status") not in VALID_VERIFICATION_STATUSES:
            errors.append(
                f"invalid provenance.verification_status: {prov.get('verification_status')!r}"
            )
        if prov.get("axiom_gate_status") not in VALID_AXIOM_GATE_STATUSES:
            errors.append(
                f"invalid provenance.axiom_gate_status: {prov.get('axiom_gate_status')!r}"
            )
        if (
            prov.get("verification_status") == "LEAN_VERIFIED"
            and prov.get("axiom_gate_status") != "clean_standard_axioms_only"
        ):
            errors.append(
                "LEAN_VERIFIED certificate must have axiom_gate_status='clean_standard_axioms_only'"
            )
        if prov.get("verification_status") == "LEAN_VERIFIED" and not prov.get("lean_module"):
            errors.append("LEAN_VERIFIED certificate must specify provenance.lean_module")

    # Optional signature check
    if "signature" in cert and cert["signature"] is not None:
        if isinstance(cert["signature"], Mapping):
            errors.extend(
                _reject_extra_keys(cert["signature"], ALLOWED_SIGNATURE_KEYS, "signature")
            )
        try:
            sig_verified = verify_certificate_signature(cert)
        except SignatureError as exc:
            errors.append(str(exc))
    elif require_signature:
        errors.append("signature required but missing")

    if errors:
        return VerificationResult(
            ok=False,
            certificate_id=cert_id,
            certificate_kind=cert_kind,
            game_family=game_family,
            payoff_semantics=payoff_semantics,
            game_hash_sha256=declared_hash,
            signature_verified=sig_verified,
            errors=tuple(errors),
        )

    assert isinstance(game_def, Mapping)

    try:
        eps = decode_exact_number(cert.get("epsilon"), field="epsilon")
        declared_eps_str = exact_str(eps)
        if eps < Fraction(0):
            raise CertificateError(f"epsilon must be >= 0, got {declared_eps_str}")

        if cert_kind == "nonexistence_certificate":
            claim = cert.get("nonexistence_claim")
            if not isinstance(claim, Mapping):
                raise CertificateError("nonexistence_certificate requires nonexistence_claim")
            extra_claim = _reject_extra_keys(claim, ALLOWED_NONEXISTENCE_KEYS, "nonexistence_claim")
            if extra_claim:
                raise CertificateError(extra_claim[0])
            if not claim.get("excluded_class") or not claim.get("statement"):
                raise CertificateError("nonexistence_claim requires excluded_class and statement")
            thresh = decode_exact_number(
                claim.get("threshold_epsilon"), field="nonexistence_claim.threshold_epsilon"
            )
            if thresh <= Fraction(0):
                raise CertificateError("nonexistence threshold_epsilon must be > 0")
            if thresh != eps:
                raise CertificateError(
                    f"nonexistence threshold_epsilon ({exact_str(thresh)}) "
                    f"!= epsilon ({declared_eps_str})"
                )
        else:
            profile = cert.get("strategy_profile")
            if not isinstance(profile, Mapping):
                raise CertificateError("witness certificate requires strategy_profile")
            extra_prof = _reject_extra_keys(profile, ALLOWED_STRATEGY_KEYS, "strategy_profile")
            if extra_prof:
                raise CertificateError(extra_prof[0])
            declared_values = cert.get("value_vector")
            declared_regret = decode_exact_number(
                cert.get("max_unilateral_regret"), field="max_unilateral_regret"
            )

            computed_values: Any = None
            if game_family in {"quitting", "cyclic"}:
                computed_regret, computed_values = _verify_quitting_or_cyclic(
                    game_def, profile, declared_values
                )
            elif game_family == "absorbing":
                computed_regret, computed_values = _verify_absorbing(
                    game_def, profile, declared_values
                )
            elif game_family == "stochastic_normal_form":
                computed_regret, computed_values = _verify_normal_form(
                    game_def, profile, declared_values
                )
            elif game_family == "multi_state_non_absorbing":
                computed_regret, computed_values = _verify_multi_state(
                    game_def, profile, declared_values, payoff_semantics
                )
            else:
                raise CertificateError(f"unsupported game_family: {game_family!r}")

            computed_regret_str = exact_str(computed_regret)
            if declared_regret != computed_regret:
                raise CertificateError(
                    f"max_unilateral_regret mismatch: declared {exact_str(declared_regret)} "
                    f"!= computed {computed_regret_str}"
                )
            if computed_regret > eps:
                raise CertificateError(
                    f"computed max_unilateral_regret ({computed_regret_str}) "
                    f"> epsilon ({declared_eps_str})"
                )
            if cert_kind == "exact_equilibrium_witness" and (
                computed_regret != Fraction(0) or eps != Fraction(0)
            ):
                raise CertificateError(
                    f"exact_equilibrium_witness requires regret == epsilon == 0, "
                    f"got regret={computed_regret_str}, epsilon={declared_eps_str}"
                )

            # Optional P2 liminf/limsup envelope consistency check
            p2_bounds = cert.get("p2_bounds")
            if p2_bounds is not None:
                if not isinstance(p2_bounds, Mapping):
                    raise CertificateError("p2_bounds must be an object")
                extra_p2 = _reject_extra_keys(p2_bounds, ALLOWED_P2_BOUNDS_KEYS, "p2_bounds")
                if extra_p2:
                    raise CertificateError(extra_p2[0])
                lows_raw = p2_bounds.get("liminf_lower")
                highs_raw = p2_bounds.get("limsup_upper")
                if not isinstance(lows_raw, list) or not isinstance(highs_raw, list):
                    raise CertificateError("p2_bounds requires liminf_lower and limsup_upper lists")
                if len(lows_raw) != len(highs_raw) or not lows_raw:
                    raise CertificateError("p2_bounds lists must be non-empty and equal length")
                lows = [
                    decode_exact_number(v, field=f"p2_bounds.liminf_lower[{i}]")
                    for i, v in enumerate(lows_raw)
                ]
                highs = [
                    decode_exact_number(v, field=f"p2_bounds.limsup_upper[{i}]")
                    for i, v in enumerate(highs_raw)
                ]
                ref_vec: list[ExactNumber] | None = None
                if isinstance(computed_values, list) and computed_values:
                    if isinstance(computed_values[0], list):
                        ref_vec = computed_values[0]
                    else:
                        ref_vec = computed_values
                if isinstance(computed_values, Mapping):
                    vectors = list(computed_values.values())
                elif ref_vec is not None:
                    vectors = [ref_vec]
                else:
                    raise CertificateError("p2_bounds requires computed values")
                if len(lows) != game_def["players"]:
                    raise CertificateError("p2_bounds length mismatch with player count")
                two_eps = Fraction(2) * eps
                for idx, (lo_v, hi_v) in enumerate(zip(lows, highs, strict=True)):
                    if lo_v > hi_v:
                        raise CertificateError(f"p2_bounds[{idx}]: liminf_lower > limsup_upper")
                    if hi_v - lo_v > two_eps:
                        raise CertificateError(
                            f"p2_bounds[{idx}]: limsup - liminf exceeds 2*epsilon"
                        )
                    if any(row[idx] < lo_v or row[idx] > hi_v for row in vectors):
                        raise CertificateError(
                            f"p2_bounds[{idx}]: value outside [liminf_lower, limsup_upper]"
                        )

            # Optional payoff_bound consistency check
            pbound = cert.get("payoff_bound")
            if isinstance(pbound, Mapping):
                if "scale_factor" in pbound and decode_exact_number(pbound["scale_factor"]) <= 0:
                    raise CertificateError("payoff_bound.scale_factor must be > 0")
                extra_pb = _reject_extra_keys(pbound, ALLOWED_PAYOFF_BOUND_KEYS, "payoff_bound")
                if extra_pb:
                    raise CertificateError(extra_pb[0])
                if "scale_factor" in pbound and "rescaled_max_regret" in pbound:
                    sf = decode_exact_number(
                        pbound["scale_factor"], field="payoff_bound.scale_factor"
                    )
                    resc = decode_exact_number(
                        pbound["rescaled_max_regret"], field="payoff_bound.rescaled_max_regret"
                    )
                    if sf <= Fraction(0):
                        raise CertificateError("payoff_bound.scale_factor must be > 0")
                    if computed_regret * sf != resc:
                        raise CertificateError(
                            f"payoff_bound.rescaled_max_regret mismatch: "
                            f"{exact_str(computed_regret * sf)} != {exact_str(resc)}"
                        )
    except (ValueError, ArithmeticError, IndexError, KeyError, TypeError, RecursionError) as exc:
        errors.append(str(exc))

    return VerificationResult(
        ok=not errors,
        certificate_id=cert_id,
        certificate_kind=cert_kind,
        game_family=game_family,
        payoff_semantics=payoff_semantics,
        game_hash_sha256=declared_hash,
        computed_max_regret=computed_regret_str,
        declared_epsilon=declared_eps_str,
        signature_verified=sig_verified,
        errors=tuple(errors),
    )


def verify_certificate_file(
    path: Path | str,
    *,
    require_signature: bool = False,
    max_bytes: int = MAX_CERT_BYTES,
) -> VerificationResult:
    """Load JSON without float coercion and verify a ``uniform-cert-v1`` file."""
    file_path = Path(path)
    max_bytes = min(MAX_CERT_BYTES, max_bytes)
    with file_path.open("rb") as stream:
        raw_bytes = stream.read(max_bytes + 1)
    if len(raw_bytes) > max_bytes:
        return VerificationResult(
            ok=False,
            certificate_id=file_path.name,
            certificate_kind="<oversized>",
            game_family="<oversized>",
            payoff_semantics="<oversized>",
            game_hash_sha256="",
            errors=(f"certificate payload size {len(raw_bytes)} exceeds max_bytes={max_bytes}",),
        )

    def _reject_float_parse(val: str) -> Any:
        raise NumberFormatError(f"IEEE-754 float literal forbidden in certificate JSON: {val!r}")

    def _reject_constant_parse(val: str) -> Any:
        raise NumberFormatError(f"non-finite JSON constant forbidden: {val!r}")

    try:
        doc = json.loads(
            raw_bytes.decode("utf-8"),
            object_pairs_hook=unique,
            parse_float=_reject_float_parse,
            parse_constant=_reject_constant_parse,
        )
    except (ValueError, RecursionError) as exc:
        return VerificationResult(
            ok=False,
            certificate_id=file_path.name,
            certificate_kind="<parse_error>",
            game_family="<parse_error>",
            payoff_semantics="<parse_error>",
            game_hash_sha256="",
            errors=(str(exc),),
        )
    if not isinstance(doc, Mapping):
        return VerificationResult(
            ok=False,
            certificate_id=file_path.name,
            certificate_kind="<invalid>",
            game_family="<invalid>",
            payoff_semantics="<invalid>",
            game_hash_sha256="",
            errors=("top-level JSON document must be an object",),
        )
    return verify_certificate(doc, require_signature=require_signature)
