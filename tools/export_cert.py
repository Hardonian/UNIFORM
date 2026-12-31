#!/usr/bin/env python3
"""Export Lean-grounded and P5 Sturm-certified ``uniform-cert-v1`` certificates.

All numbers are constructed directly in exact ``fractions.Fraction`` or Sturm-certified
``RealAlgebraicNumber`` arithmetic — zero floating-point values or rounding ever participate.
Every exported certificate is verified by ``tools.uniform_cert.verify_certificate`` before writing.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.uniform_cert import (  # noqa: E402
    QPoly,
    RealAlgebraicNumber,
    canonical_game_hash,
    encode_algebraic_sturm,
    encode_rational,
    verify_certificate,
)

DEFAULT_OUT_DIR = REPO_ROOT / "certificates"
LEAN_TOOLCHAIN = (REPO_ROOT / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()

# Exact Solan-Vieille (2002/2003) payoff table matching
# lean/Uniform/MathEconLib991SolanVieille.lean:rawPayoffNat verbatim.
SV_RAW_PAYOFFS: dict[int, tuple[int, int, int, int]] = {
    1: (1, 4, 0, 0),
    2: (4, 1, 0, 0),
    3: (1, 1, 1, 1),
    4: (0, 0, 1, 4),
    5: (1, 1, 1, 0),
    6: (0, 1, 1, 1),
    7: (1, 0, 0, 0),
    8: (0, 0, 4, 1),
    9: (1, 0, 1, 1),
    10: (1, 1, 0, 1),
    11: (0, 1, 0, 0),
    12: (1, 1, 1, 1),
    13: (0, 0, 0, 1),
    14: (0, 0, 1, 0),
    15: (-1, -1, -1, -1),
}


def _git_commit_sha() -> str:
    try:
        completed = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        sha = completed.stdout.strip()
        return sha if len(sha) >= 7 else "unknown"
    except Exception:
        return "unknown"


def _sv_game_definition(*, scale: Fraction = Fraction(1)) -> dict[str, Any]:
    return {
        "family": "quitting",
        "players": 4,
        "player_names": ["P1", "P2", "P3", "P4"],
        "continuation": [encode_rational(0) for _ in range(4)],
        "payoffs": {
            str(mask): [encode_rational(Fraction(v) * scale) for v in vec]
            for mask, vec in SV_RAW_PAYOFFS.items()
        },
        "metadata": {
            "source": "Solan & Vieille (2003), IJGT 31, 365-381, Fig. 2",
            "lean_definition": "Uniform.MathEconLib991.SolanVieille2002.rawPayoffNat",
            "scale": str(scale),
        },
    }


def build_solan_vieille_raw_cert(commit_sha: str) -> dict[str, Any]:
    """Build Lean-verified Solan-Vieille 4-player quitting witness `(1/4, 1/4)` (raw B=4)."""
    game_def = _sv_game_definition(scale=Fraction(1))
    q = Fraction(1, 4)
    phase0_vals = [Fraction(181, 175), Fraction(244, 175), Fraction(172, 175), Fraction(228, 175)]
    phase1_vals = [Fraction(244, 175), Fraction(181, 175), Fraction(228, 175), Fraction(172, 175)]
    raw_regret = Fraction(128, 6475)
    rescaled_regret = Fraction(32, 6475)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "solan-vieille-4p-quitting-quarter-raw",
        "title": "Solan-Vieille (2002/2003) 4-Player Quitting Game Rational Witness (1/4, 1/4) Raw",
        "certificate_kind": "epsilon_equilibrium_witness",
        "game_family": "quitting",
        "payoff_semantics": "discounted_normalized",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "phase_0": [encode_rational(v) for v in phase0_vals],
            "phase_1": [encode_rational(v) for v in phase1_vals],
        },
        "strategy_profile": {
            "kind": "periodic_quitting",
            "period": 2,
            "phases": [
                [encode_rational(q), encode_rational(0), encode_rational(q), encode_rational(0)],
                [encode_rational(0), encode_rational(q), encode_rational(0), encode_rational(q)],
            ],
        },
        "epsilon": encode_rational(raw_regret),
        "max_unilateral_regret": encode_rational(raw_regret),
        "payoff_bound": {
            "raw_bound": encode_rational(4),
            "scale_factor": encode_rational(Fraction(1, 4)),
            "rescaled_max_regret": encode_rational(rescaled_regret),
        },
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Audit.RationalCertificate",
            "lean_theorems": [
                "Uniform.Audit.RationalCertificate.svRaw_cert_passes",
                "Uniform.Audit.RationalCertificate.svRaw_maxRegret_exact",
                "Uniform.Audit.RationalCertificate.svRawReceipt_delivers_discounted",
                "Uniform.Phase7.svRaw_periodic_cert_passes",
                "Uniform.Phase7.solanVieille2002Scaled_delivers_at_C_cycle",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "source_citation": "E. Solan & N. Vieille (2003), IJGT 31, 365-381",
        },
    }


def build_solan_vieille_rescaled_cert(commit_sha: str) -> dict[str, Any]:
    """Build Lean-verified 1/4-rescaled Solan-Vieille witness `(x, z) = (1/4, 1/4)` (B=1)."""
    scale = Fraction(1, 4)
    game_def = _sv_game_definition(scale=scale)
    q = Fraction(1, 4)
    phase0_vals = [
        Fraction(181, 700),
        Fraction(61, 175),
        Fraction(43, 175),
        Fraction(57, 175),
    ]
    phase1_vals = [
        Fraction(61, 175),
        Fraction(181, 700),
        Fraction(57, 175),
        Fraction(43, 175),
    ]
    rescaled_regret = Fraction(32, 6475)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "solan-vieille-4p-quitting-quarter-rescaled",
        "title": "Solan-Vieille (2002/2003) 4-Player Quitting Game Rescaled Witness (1/4, 1/4)",
        "certificate_kind": "epsilon_equilibrium_witness",
        "game_family": "quitting",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "phase_0": [encode_rational(v) for v in phase0_vals],
            "phase_1": [encode_rational(v) for v in phase1_vals],
        },
        "strategy_profile": {
            "kind": "periodic_quitting",
            "period": 2,
            "phases": [
                [encode_rational(q), encode_rational(0), encode_rational(q), encode_rational(0)],
                [encode_rational(0), encode_rational(q), encode_rational(0), encode_rational(q)],
            ],
        },
        "epsilon": encode_rational(rescaled_regret),
        "max_unilateral_regret": encode_rational(rescaled_regret),
        "payoff_bound": {
            "raw_bound": encode_rational(1),
            "scale_factor": encode_rational(1),
            "rescaled_max_regret": encode_rational(rescaled_regret),
        },
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Audit.RationalCertificate",
            "lean_theorems": [
                "Uniform.Audit.RationalCertificate.svRescaled_cert_passes",
                "Uniform.Audit.RationalCertificate.svRescaled_maxRegret_exact",
                "Uniform.Phase7.solanVieille2002Scaled_delivers_at_C_cycle",
                "Uniform.Phase7.solanVieille2002Scaled_delivers_at_C_stage_g0",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "source_citation": "E. Solan & N. Vieille (2003), IJGT 31, 365-381",
        },
    }


def build_two_player_absorbing_cert(commit_sha: str) -> dict[str, Any]:
    """Build Lean-verified 2-player stochastic absorbing witness (`twoPlayerAbsorbingReceipt`)."""
    game_def = {
        "family": "absorbing",
        "players": 2,
        "player_names": ["P1", "P2"],
        "absorbing_table": {
            "exit_prob": {
                "0": encode_rational(0),
                "1": encode_rational(Fraction(1, 2)),
                "2": encode_rational(Fraction(1, 4)),
                "3": encode_rational(1),
            },
            "exit_payoff": {
                "0": [encode_rational(0), encode_rational(0)],
                "1": [encode_rational(1), encode_rational(0)],
                "2": [encode_rational(0), encode_rational(1)],
                "3": [encode_rational(2), encode_rational(2)],
            },
            "live_payoff": {
                "0": [encode_rational(0), encode_rational(0)],
                "1": [encode_rational(0), encode_rational(0)],
                "2": [encode_rational(0), encode_rational(0)],
                "3": [encode_rational(0), encode_rational(0)],
            },
        },
        "metadata": {
            "lean_definition": "Uniform.Audit.RationalCertificate.twoPlayerAbsorbingWitness",
        },
    }
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "two-player-absorbing-witness",
        "title": "Two-Player Stochastic Absorbing Exact Equilibrium Witness",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "absorbing",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": [encode_rational(2), encode_rational(2)],
        "strategy_profile": {
            "kind": "stationary_absorbing",
            "quit_probabilities": [encode_rational(1), encode_rational(1)],
        },
        "epsilon": encode_rational(0),
        "max_unilateral_regret": encode_rational(0),
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Audit.RationalCertificate",
            "lean_theorems": [
                "Uniform.Audit.RationalCertificate.twoPlayerAbsorbing_cert_passes",
                "Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
        },
    }


def build_cyclic_3p_period3_cert(commit_sha: str) -> dict[str, Any]:
    """Build Lean-verified 3-player period-3 cyclic quitting witness."""
    payoffs = {
        "1": [encode_rational(2), encode_rational(0), encode_rational(3)],
        "2": [encode_rational(3), encode_rational(2), encode_rational(0)],
        "3": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
        "4": [encode_rational(0), encode_rational(3), encode_rational(2)],
        "5": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
        "6": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
        "7": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
    }
    game_def = {
        "family": "cyclic",
        "players": 3,
        "player_names": ["P1", "P2", "P3"],
        "continuation": [encode_rational(0), encode_rational(0), encode_rational(0)],
        "payoffs": payoffs,
        "metadata": {
            "lean_definition": "Uniform.Phase7.cyclicThreePlayerTable",
        },
    }
    half = encode_rational(Fraction(1, 2))
    zero = encode_rational(0)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "cyclic-3p-period3-witness",
        "title": "Three-Player Period-3 Cyclic Quitting Game Exact Equilibrium Witness",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "cyclic",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "phase_0": [encode_rational(2), encode_rational(1), encode_rational(2)],
            "phase_1": [encode_rational(2), encode_rational(2), encode_rational(1)],
            "phase_2": [encode_rational(1), encode_rational(2), encode_rational(2)],
        },
        "strategy_profile": {
            "kind": "periodic_quitting",
            "period": 3,
            "phases": [
                [half, zero, zero],
                [zero, half, zero],
                [zero, zero, half],
            ],
        },
        "epsilon": encode_rational(0),
        "max_unilateral_regret": encode_rational(0),
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase7.PeriodicCertificate",
            "lean_theorems": [
                "Uniform.Phase7.cyclicThreePlayer_cert_passes",
                "Uniform.Phase7.cyclicThreePlayer_delivers_explicit",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
        },
    }


def build_p5_sturm_3p_irrational_cert(commit_sha: str) -> dict[str, Any]:
    """Build P5 Sturm-certified 3-player normal-form exact equilibrium at golden ratio root.

    Each player i plays 0 (safe payoff 1) or 1 (payoff 2 if (i+1, i+2) play (1, 1),
    payoff 1 if (1, 0), else 0). Indifference is q^2 + q - 1 = 0, unique root in [1/2, 2/3].
    """
    poly_coeffs = [Fraction(-1), Fraction(1), Fraction(1)]
    interval = (Fraction(1, 2), Fraction(2, 3))
    alpha_enc = encode_algebraic_sturm(poly_coeffs, interval)
    one_minus_alpha_enc = encode_algebraic_sturm(
        poly_coeffs, interval, expr_coeffs=[Fraction(1), Fraction(-1)]
    )

    tensor: dict[str, list[dict[str, str]]] = {}
    for a0 in (0, 1):
        for a1 in (0, 1):
            for a2 in (0, 1):
                acts = (a0, a1, a2)
                pay: list[int] = []
                for i in range(3):
                    if acts[i] == 0:
                        pay.append(1)
                    else:
                        nxt1 = acts[(i + 1) % 3]
                        nxt2 = acts[(i + 2) % 3]
                        if nxt1 == 1 and nxt2 == 1:
                            pay.append(2)
                        elif nxt1 == 1 and nxt2 == 0:
                            pay.append(1)
                        else:
                            pay.append(0)
                tensor[f"{a0},{a1},{a2}"] = [encode_rational(v) for v in pay]

    game_def = {
        "family": "stochastic_normal_form",
        "players": 3,
        "player_names": ["P1", "P2", "P3"],
        "actions": [["S", "R"], ["S", "R"], ["S", "R"]],
        "payoff_tensor": tensor,
        "metadata": {
            "frontier": "P5",
            "defining_polynomial": "x^2 + x - 1 = 0",
            "lean_sturm_module": "Uniform.Phase8.SturmCert",
        },
    }
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "p5-sturm-3p-golden-exact",
        "title": (
            "P5 Sturm-Certified 3-Player Irrational Algebraic Exact Equilibrium (x^2 + x - 1 = 0)"
        ),
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "stochastic_normal_form",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": [encode_rational(1), encode_rational(1), encode_rational(1)],
        "strategy_profile": {
            "kind": "mixed_normal_form",
            "mixed_strategies": [
                [one_minus_alpha_enc, alpha_enc],
                [one_minus_alpha_enc, alpha_enc],
                [one_minus_alpha_enc, alpha_enc],
            ],
        },
        "epsilon": encode_rational(0),
        "max_unilateral_regret": encode_rational(0),
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase12.BenchmarkReceipts",
            "lean_theorems": [
                "Uniform.Phase8.SturmCert.goldenPoly_sturm_certified",
                "Uniform.Phase8.SturmCert.goldenPoly_unique_real_root",
                "Uniform.Phase12.BenchmarkReceipts.p5Golden3pGame_stage_eq_one_any_dev",
                "Uniform.Phase12.BenchmarkReceipts.p5Golden3pGame_isUniformEquilibriumPayoff",
                "Uniform.Phase12.BenchmarkReceipts.p5Golden3pGame_isUniformCorrelatedEquilibriumPayoff",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "Sturm root isolation, unique real root, and full 3-player history-dependent "
                "0-regret uniform equilibrium at (1, 1, 1) all kernel-verified in Lean 4.36.0 "
                "(Uniform.Phase8.SturmCert & Uniform.Phase12.BenchmarkReceipts)."
            ),
        },
    }


def build_p5_sturm_sv_exact_cert(commit_sha: str) -> dict[str, Any]:
    """Build P5 Sturm-certified exact period-2 Solan-Vieille algebraic witness (0 regret!)."""
    game_def = _sv_game_definition(scale=Fraction(1))
    poly_coeffs = [Fraction(15), Fraction(-96), Fraction(179), Fraction(-121), Fraction(27)]
    interval = (Fraction(1, 4), Fraction(27, 100))
    poly = QPoly(tuple(poly_coeffs))
    z_alg = RealAlgebraicNumber(poly, interval[0], interval[1], QPoly((Fraction(0), Fraction(1))))
    x_expr = (Fraction(-5, 44), Fraction(3, 44), Fraction(127, 22), Fraction(-135, 44))
    x_alg = RealAlgebraicNumber(poly, interval[0], interval[1], QPoly(x_expr))

    # Compute exact algebraic phase-0 and phase-1 values directly in Q[z]/(p(z))!
    from tools.uniform_cert.verifier import _quitting_periodic_values

    payoffs_frac = {mask: [Fraction(v) for v in vec] for mask, vec in SV_RAW_PAYOFFS.items()}
    vals = _quitting_periodic_values(
        4,
        [Fraction(0)] * 4,
        payoffs_frac,
        [
            [x_alg, Fraction(0), z_alg, Fraction(0)],
            [Fraction(0), x_alg, Fraction(0), z_alg],
        ],
    )

    def _encode_alg(v: Fraction | RealAlgebraicNumber) -> dict[str, Any]:
        if isinstance(v, Fraction):
            return encode_rational(v)
        return encode_algebraic_sturm(poly_coeffs, interval, expr_coeffs=v.expr.coeffs)

    x_enc = encode_algebraic_sturm(poly_coeffs, interval, expr_coeffs=x_expr)
    z_enc = encode_algebraic_sturm(poly_coeffs, interval)
    zero_enc = encode_rational(0)

    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "p5-sturm-solan-vieille-4p-exact",
        "title": "P5 Sturm-Certified Exact Algebraic Solan-Vieille Period-2 Equilibrium (0 Regret)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "quitting",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "phase_0": [_encode_alg(v) for v in vals[0]],
            "phase_1": [_encode_alg(v) for v in vals[1]],
        },
        "strategy_profile": {
            "kind": "periodic_quitting",
            "period": 2,
            "phases": [
                [x_enc, zero_enc, z_enc, zero_enc],
                [zero_enc, x_enc, zero_enc, z_enc],
            ],
        },
        "epsilon": encode_rational(0),
        "max_unilateral_regret": encode_rational(0),
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Cert.QuotientField",
            "lean_theorems": [
                "Uniform.Cert.SturmSoundness.sturmVariationDrop_eq_card_roots",
                "Uniform.Cert.QuotientField.svExact_delivers_average",
                "Uniform.Cert.QuotientField.svExact_isUniformEquilibriumPayoff",
                "Uniform.Cert.QuotientField.svExactScaled_isUniformEquilibriumPayoff",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "source_citation": "E. Solan & N. Vieille (2003), IJGT 31, 365-381",
            "notes": (
                "General-degree Sturm root-counting soundness (Uniform.Cert.SturmSoundness) and "
                "in-kernel Q[z]/(svQuartic) zero-regret Game.Delivers / IsUniformEquilibriumPayoff "
                "verification (Uniform.Cert.QuotientField) are machine-checked in Lean 4.36.0 "
                "with zero sorry and standard axioms only."
            ),
        },
    }


def build_five_player_spe_nonexistence_cert(commit_sha: str) -> dict[str, Any]:
    """Build Lean-verified 5-player quitting-game SPE nonexistence certificate (`fiveGame`)."""
    c_val = Fraction(1 - 10**6)
    without_zero_table: dict[int, tuple[Fraction, ...]] = {
        0: (Fraction(1), Fraction(-1), Fraction(-1), Fraction(-1), Fraction(-1)),
        1: (Fraction(1), Fraction(0), Fraction(1, 4), Fraction(-1), Fraction(2)),
        2: (Fraction(1), Fraction(4), Fraction(0), Fraction(-1), Fraction(-1)),
        3: (Fraction(1), Fraction(0), Fraction(1, 4), Fraction(-2), Fraction(1)),
        4: (Fraction(1), Fraction(2), Fraction(-1), Fraction(0), Fraction(4)),
        5: (Fraction(1), Fraction(0), Fraction(-3, 4), Fraction(0), Fraction(6)),
        6: (Fraction(1), Fraction(6), Fraction(-1), Fraction(0), Fraction(3)),
        7: (Fraction(1), Fraction(0), Fraction(-3, 4), Fraction(0), Fraction(5)),
        8: (Fraction(1), Fraction(-1), Fraction(1, 4), Fraction(4), Fraction(0)),
        9: (Fraction(1), Fraction(0), Fraction(1, 2), Fraction(3), Fraction(0)),
        10: (Fraction(1), Fraction(3), Fraction(1, 4), Fraction(3), Fraction(0)),
        11: (Fraction(1), Fraction(0), Fraction(1, 2), Fraction(2), Fraction(0)),
        12: (c_val, Fraction(1), Fraction(-3, 4), Fraction(8), Fraction(0)),
        13: (c_val, Fraction(0), Fraction(-1, 2), Fraction(8), Fraction(0)),
        14: (c_val, Fraction(5), Fraction(-3, 4), Fraction(8), Fraction(0)),
        15: (c_val, Fraction(0), Fraction(-1, 2), Fraction(8), Fraction(0)),
    }
    base_p0 = (Fraction(0), Fraction(2), Fraction(1), Fraction(20), Fraction(2))
    payoffs: dict[str, list[dict[str, str]]] = {}
    for mask in range(1, 32):
        a0 = (mask & 1) == 1
        k = (mask >> 1) & 15
        wz = without_zero_table[k]
        if not a0:
            vec = list(wz)
        elif k == 0:
            vec = [Fraction(0), Fraction(2), Fraction(201, 200), Fraction(20), Fraction(2)]
        else:
            vec = [
                wz[0] + Fraction(1, 100),
                *(Fraction(1) if ((mask >> i) & 1) == 1 else base_p0[i] for i in range(1, 5)),
            ]
        payoffs[str(mask)] = [encode_rational(v) for v in vec]

    game_def = {
        "family": "quitting",
        "players": 5,
        "player_names": ["P0", "P1", "P2", "P3", "P4"],
        "continuation": [encode_rational(v) for v in without_zero_table[0]],
        "payoffs": payoffs,
        "metadata": {
            "lean_definition": "Uniform.CardozoQuittingSPE2026.fiveGame",
            "source": "M. Cardozo (2026), arXiv:2612.27767v1, Appendix C.2",
        },
    }
    thresh = Fraction(1, 6 * 10**30)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "cardozo-5p-quitting-spe-nonexistence",
        "title": (
            "Cardozo (2026) Five-Player Quitting Game Undiscounted SPE Nonexistence Certificate"
        ),
        "certificate_kind": "nonexistence_certificate",
        "game_family": "quitting",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": None,
        "strategy_profile": None,
        "epsilon": encode_rational(thresh),
        "max_unilateral_regret": None,
        "nonexistence_claim": {
            "excluded_class": "all_history_dependent_behavioral_profiles_undiscounted_spe",
            "threshold_epsilon": encode_rational(thresh),
            "statement": (
                "No behavioral strategy profile sigma is an undiscounted subgame-perfect "
                "epsilon-equilibrium of fiveGame at epsilon = 1 / (6 * 10^30)."
            ),
        },
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.CardozoQuittingSPE2026",
            "lean_theorems": [
                "Uniform.CardozoQuittingSPE2026.five_behavioral",
                "Uniform.CardozoQuittingSPE2026.open_five_exclusion",
                "Uniform.CardozoQuittingSPE2026.contingent_five",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "source_citation": "M. Cardozo (2026), arXiv:2612.27767v1",
        },
    }


def export_all(out_dir: Path = DEFAULT_OUT_DIR, *, check_only: bool = False) -> list[Path]:
    commit_sha = _git_commit_sha()
    builders: list[tuple[str, dict[str, Any]]] = [
        ("solan_vieille_4p_quitting.cert.json", build_solan_vieille_raw_cert(commit_sha)),
        (
            "solan_vieille_4p_quitting_rescaled.cert.json",
            build_solan_vieille_rescaled_cert(commit_sha),
        ),
        ("two_player_absorbing_witness.cert.json", build_two_player_absorbing_cert(commit_sha)),
        ("cyclic_3p_period3_witness.cert.json", build_cyclic_3p_period3_cert(commit_sha)),
        ("p5_sturm_3p_irrational.cert.json", build_p5_sturm_3p_irrational_cert(commit_sha)),
        ("p5_sturm_solan_vieille_exact.cert.json", build_p5_sturm_sv_exact_cert(commit_sha)),
        (
            "five_player_spe_nonexistence.cert.json",
            build_five_player_spe_nonexistence_cert(commit_sha),
        ),
    ]
    out_dir.mkdir(parents=True, exist_ok=True)
    written: list[Path] = []
    for filename, cert in builders:
        res = verify_certificate(cert)
        if not res.ok:
            raise RuntimeError(f"Exported certificate {filename} failed self-check: {res.errors}")
        target = out_dir / filename
        rendered = json.dumps(cert, indent=2, sort_keys=False) + "\n"
        if check_only:
            if not target.exists():
                raise RuntimeError(f"Missing checked-in certificate: {target}")
            existing = json.loads(target.read_text(encoding="utf-8"))
            existing_res = verify_certificate(existing)
            if not existing_res.ok:
                raise RuntimeError(
                    f"Checked-in certificate {target} failed verification: {existing_res.errors}"
                )
        else:
            target.write_text(rendered, encoding="utf-8", newline="\n")
        written.append(target)
    return written


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument("--check", action="store_true", help="Verify existing certificates only.")
    args = parser.parse_args(argv)
    paths = export_all(args.out_dir, check_only=args.check)
    for p in paths:
        print(f"OK {p.relative_to(REPO_ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
