"""Numerical-to-formal bridge (``propose -> verify -> certify``).

Takes a candidate strategy profile (exact rational or P5 Sturm-isolated real algebraic root)
for a UNIFORM game IR, independently computes exact values and exact unilateral deviation
regret, rejects invalid or regret-exceeding candidates, and emits a validated
``uniform-cert-v1`` draft certificate (honestly marked ``ORACLE_VERIFIED``) plus an optional
Lean 4.36.0 formalization template.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from tools.uniform_cert.numbers import (
    ExactNumber,
    NumberFormatError,
    decode_exact_number,
    encode_algebraic_sturm,
    encode_rational,
    exact_str,
    reject_floats,
)
from tools.uniform_cert.sturm import RealAlgebraicNumber, SturmCertificateError
from tools.uniform_cert.verifier import (
    CertificateError,
    VerificationResult,
    _verify_absorbing,
    _verify_multi_state,
    _verify_normal_form,
    _verify_quitting_or_cyclic,
    canonical_game_hash,
    verify_certificate,
)


class BridgeRejectionError(ValueError):
    """Raised when a candidate profile fails exact validation or exceeds target epsilon."""


@dataclass(frozen=True)
class CertifiedDraft:
    """Output of ``propose_verify_certify`` containing the verified JSON draft and result."""

    certificate: dict[str, Any]
    verification: VerificationResult


def _encode_exact(val: ExactNumber) -> dict[str, Any]:
    if isinstance(val, Fraction):
        return encode_rational(val)
    if isinstance(val, RealAlgebraicNumber):
        rat = val.as_rational_if_exact()
        if rat is not None:
            return encode_rational(rat)
        return encode_algebraic_sturm(
            val.poly.coeffs,
            (val.lo, val.hi),
            expr_coeffs=val.expr.coeffs,
        )
    raise TypeError(f"unsupported exact number type: {type(val).__name__}")


def _compute_candidate_values_and_regret(
    game_def: Mapping[str, Any],
    strategy_profile: Mapping[str, Any],
    payoff_semantics: str,
) -> tuple[Any, ExactNumber]:
    """Independently compute exact value_vector (encoded) and exact max unilateral regret."""
    family = game_def.get("family")
    # First evaluate values with a dummy matching pass by calling the underlying evaluators.
    # Rather than duplicating math, we compute exact values via the verifier's own evaluators
    # using a thin two-step exact computation.
    if family in {"quitting", "cyclic"}:
        n = int(game_def["players"])
        from tools.uniform_cert.numbers import parse_canonical_rational
        from tools.uniform_cert.verifier import _quitting_periodic_values

        cont = [
            parse_canonical_rational(c, field=f"continuation[{i}]")
            for i, c in enumerate(game_def["continuation"])
        ]
        payoffs = {
            mask: [
                parse_canonical_rational(v, field=f"payoffs['{mask}'][{i}]")
                for i, v in enumerate(game_def["payoffs"][str(mask)])
            ]
            for mask in range(1, 1 << n)
        }
        phases = [
            [decode_exact_number(v, field=f"phases[{ph}][{i}]") for i, v in enumerate(row)]
            for ph, row in enumerate(strategy_profile["phases"])
        ]
        vals = _quitting_periodic_values(n, cont, payoffs, phases)
        enc_vals: Any = {
            f"phase_{ph}": [_encode_exact(v) for v in row] for ph, row in enumerate(vals)
        }
        regret, _ = _verify_quitting_or_cyclic(game_def, strategy_profile, enc_vals)
        return enc_vals, regret

    if family == "absorbing":
        n = int(game_def["players"])
        table = game_def["absorbing_table"]
        from tools.uniform_cert.numbers import exact_div, exact_sum, parse_canonical_rational
        from tools.uniform_cert.verifier import _quitting_weight

        q = [
            decode_exact_number(v, field=f"quit_probabilities[{i}]")
            for i, v in enumerate(strategy_profile["quit_probabilities"])
        ]
        ep = {m: parse_canonical_rational(table["exit_prob"][str(m)]) for m in range(1 << n)}
        epay = {
            m: [parse_canonical_rational(v) for v in table["exit_payoff"][str(m)]]
            for m in range(1 << n)
        }
        lpay = {
            m: [parse_canonical_rational(v) for v in table["live_payoff"][str(m)]]
            for m in range(1 << n)
        }
        haz = exact_sum([_quitting_weight(q, m) * ep[m] for m in range(1 << n)])
        vals_abs: list[ExactNumber] = []
        for i in range(n):
            if haz == Fraction(0):
                vals_abs.append(
                    exact_sum([_quitting_weight(q, m) * lpay[m][i] for m in range(1 << n)])
                )
            else:
                rew = exact_sum(
                    [_quitting_weight(q, m) * ep[m] * epay[m][i] for m in range(1 << n)]
                )
                vals_abs.append(exact_div(rew, haz))
        enc_vals = [_encode_exact(v) for v in vals_abs]
        regret, _ = _verify_absorbing(game_def, strategy_profile, enc_vals)
        return enc_vals, regret

    if family == "stochastic_normal_form":
        import itertools

        from tools.uniform_cert.numbers import exact_prod, parse_canonical_rational

        n = int(game_def["players"])
        actions = game_def["actions"]
        tensor = game_def["payoff_tensor"]
        mixed = [
            [
                decode_exact_number(v, field=f"mixed_strategies[{i}][{a}]")
                for a, v in enumerate(dist)
            ]
            for i, dist in enumerate(strategy_profile["mixed_strategies"])
        ]
        totals: list[ExactNumber] = [Fraction(0) for _ in range(n)]
        for combo in itertools.product(*(range(len(a)) for a in actions)):
            key = ",".join(str(c) for c in combo)
            prob = exact_prod([mixed[i][combo[i]] for i in range(n)])
            if prob == Fraction(0):
                continue
            for i in range(n):
                totals[i] = totals[i] + prob * parse_canonical_rational(tensor[key][i])
        enc_vals = [_encode_exact(v) for v in totals]
        regret, _ = _verify_normal_form(game_def, strategy_profile, enc_vals)
        return enc_vals, regret

    if family == "multi_state_non_absorbing":
        import itertools

        from tools.uniform_cert.numbers import exact_prod, parse_canonical_rational
        from tools.uniform_cert.verifier import _exact_markov_average_values, _solve_linear_exact

        n = int(game_def["players"])
        states: list[str] = list(game_def["states"])
        s_idx = {s: idx for idx, s in enumerate(states)}
        s_count = len(states)
        strats = {
            s: [
                [
                    decode_exact_number(v, field=f"state_strategies['{s}'][{i}][{a}]")
                    for a, v in enumerate(dist)
                ]
                for i, dist in enumerate(strategy_profile["state_strategies"][s])
            ]
            for s in states
        }
        p_mat: list[list[ExactNumber]] = [[Fraction(0)] * s_count for _ in range(s_count)]
        r_pl: list[list[ExactNumber]] = [[Fraction(0)] * s_count for _ in range(n)]
        for si, s in enumerate(states):
            sizes = [len(a) for a in game_def["state_actions"][s]]
            for combo in itertools.product(*(range(sz) for sz in sizes)):
                key = ",".join(str(c) for c in combo)
                prob = exact_prod([strats[s][pl][combo[pl]] for pl in range(n)])
                if prob == Fraction(0):
                    continue
                for nxt_s, raw_p in game_def["transitions"][s][key].items():
                    p_mat[si][s_idx[nxt_s]] = p_mat[si][
                        s_idx[nxt_s]
                    ] + prob * parse_canonical_rational(raw_p)
                for pl in range(n):
                    r_pl[pl][si] = r_pl[pl][si] + prob * parse_canonical_rational(
                        game_def["stage_rewards"][s][key][pl]
                    )
        vals_pl: list[list[ExactNumber]] = []
        if payoff_semantics == "discounted_normalized":
            lam = parse_canonical_rational(game_def["discount_convention"]["lambda"])
            beta = Fraction(1) - lam
            sys_mat = [
                [
                    (Fraction(1) if r == c else Fraction(0)) - beta * p_mat[r][c]
                    for c in range(s_count)
                ]
                for r in range(s_count)
            ]
            for pl in range(n):
                vals_pl.append(
                    _solve_linear_exact(sys_mat, [lam * r_pl[pl][si] for si in range(s_count)])
                )
        else:
            for pl in range(n):
                vals_pl.append(_exact_markov_average_values(p_mat, r_pl[pl]))
        enc_vals = {
            states[si]: [_encode_exact(vals_pl[pl][si]) for pl in range(n)] for si in range(s_count)
        }
        regret, _ = _verify_multi_state(game_def, strategy_profile, enc_vals, payoff_semantics)
        return enc_vals, regret

    raise BridgeRejectionError(f"unsupported game family: {family!r}")


def propose_verify_certify(
    *,
    certificate_id: str,
    game_definition: Mapping[str, Any],
    strategy_profile: Mapping[str, Any],
    epsilon: Fraction | ExactNumber,
    payoff_semantics: str = "expected_average",
    title: str | None = None,
    uniform_git_commit: str = "unknown",
    lean_toolchain: str = "leanprover/lean4:v4.36.0",
) -> CertifiedDraft:
    """Execute the ``propose -> verify -> certify`` pipeline for a candidate profile.

    1. Rejects any float values anywhere in inputs.
    2. Independently computes exact values & unilateral regret over ``Fraction`` or P5 Sturm roots.
    3. Rejects invalid probabilities, ambiguous Sturm intervals, or ``regret > epsilon``.
    4. Emits a verified ``uniform-cert-v1`` draft honestly tagged ``ORACLE_VERIFIED``.
    """
    try:
        reject_floats(game_definition, "game_definition")
        reject_floats(strategy_profile, "strategy_profile")
        if isinstance(epsilon, float):
            raise NumberFormatError("epsilon must not be float")
        eps_exact: ExactNumber = Fraction(epsilon) if isinstance(epsilon, int) else epsilon
        if eps_exact < Fraction(0):
            raise BridgeRejectionError(f"epsilon must be >= 0, got {exact_str(eps_exact)}")
        enc_values, computed_regret = _compute_candidate_values_and_regret(
            game_definition, strategy_profile, payoff_semantics
        )
    except (
        CertificateError,
        NumberFormatError,
        SturmCertificateError,
        KeyError,
        TypeError,
        ZeroDivisionError,
    ) as exc:
        raise BridgeRejectionError(f"candidate rejected during exact evaluation: {exc}") from exc

    if computed_regret > eps_exact:
        raise BridgeRejectionError(
            f"candidate regret {exact_str(computed_regret)} exceeds target epsilon "
            f"{exact_str(eps_exact)}"
        )

    cert_kind = (
        "exact_equilibrium_witness"
        if computed_regret == Fraction(0) and eps_exact == Fraction(0)
        else "epsilon_equilibrium_witness"
    )
    cert: dict[str, Any] = {
        "schema_version": "uniform-cert-v1",
        "certificate_id": certificate_id,
        "title": title or f"Oracle-Verified Draft ({certificate_id})",
        "certificate_kind": cert_kind,
        "game_family": str(game_definition["family"]),
        "payoff_semantics": payoff_semantics,
        "game_definition": dict(game_definition),
        "game_hash_sha256": canonical_game_hash(game_definition),
        "value_vector": enc_values,
        "strategy_profile": dict(strategy_profile),
        "epsilon": _encode_exact(eps_exact),
        "max_unilateral_regret": _encode_exact(computed_regret),
        "provenance": {
            "verification_status": "ORACLE_VERIFIED",
            "axiom_gate_status": "oracle_only_unformalized",
            "lean_module": None,
            "lean_theorems": [],
            "uniform_git_commit": uniform_git_commit,
            "lean_toolchain": lean_toolchain,
            "notes": (
                "Generated by tools.uniform_interop.bridge.propose_verify_certify; "
                "verified by the pure-Python exact oracle, pending Lean 4.36.0 "
                "kernel formalization."
            ),
        },
    }
    res = verify_certificate(cert)
    if not res.ok:
        raise BridgeRejectionError(f"emitted draft failed self-verification: {res.errors}")
    return CertifiedDraft(certificate=cert, verification=res)


def render_lean_formalization_template(cert: Mapping[str, Any]) -> str:
    """Render a Lean 4.36.0 specification header stub (no proof escapes) for formalizing a draft."""
    cid = str(cert["certificate_id"]).replace("-", "_").replace(".", "_")
    family = str(cert["game_family"])
    game_hash = str(cert["game_hash_sha256"])
    eps = cert["epsilon"]
    eps_str = f"{eps['num']} / {eps['den']}" if eps.get("kind") == "rational" else "algebraic_sturm"
    return (
        f"-- Auto-generated UNIFORM Lean 4.36.0 formalization target stub\n"
        f"-- certificate_id : {cert['certificate_id']}\n"
        f"-- game_family    : {family}\n"
        f"-- game_hash      : {game_hash}\n"
        f"-- target_epsilon : {eps_str}\n"
        f"namespace Uniform.Draft.{cid}\n"
        f'  def gameHashSha256 : String := "{game_hash}"\n'
        f"end Uniform.Draft.{cid}\n"
    )
