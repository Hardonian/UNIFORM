#!/usr/bin/env python3
"""Reproducible Phase 8 benchmark suite generator & runner for ``benchmarks/manifest.json``.

Validates every entry in ``benchmarks/manifest.json`` using the standalone pure-Python
``tools.uniform_cert`` exact verifier, enforces honest Lean provenance consistency against
checked-in ``lean/Uniform/**/*.lean`` declarations (rejecting fabricated ``LEAN_VERIFIED``
claims), and emits deterministic Markdown and/or JSON summary tables with zero fabricated
timings.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.uniform_cert import (  # noqa: E402
    canonical_game_hash,
    encode_rational,
    verify_certificate,
    verify_certificate_file,
)
from tools.uniform_interop import (  # noqa: E402
    MarkovGameSpec,
    check_non_absorbing_cycles,
    from_markov_spec,
)

BENCHMARKS_DIR = REPO_ROOT / "benchmarks"
DEFAULT_MANIFEST = BENCHMARKS_DIR / "manifest.json"
LEAN_ROOT = REPO_ROOT / "lean"
LEAN_TOOLCHAIN = (LEAN_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()

VALID_PROVENANCE_LABELS = frozenset({"LEAN_VERIFIED", "ORACLE_VERIFIED", "PROPOSED"})


def _build_three_player_absorbing_proposed(commit_sha: str) -> dict[str, Any]:
    """3-player stochastic absorbing benchmark (ORACLE_VERIFIED / PROPOSED for Lean receipt)."""
    exit_prob: dict[str, dict[str, str]] = {}
    exit_payoff: dict[str, list[dict[str, str]]] = {}
    live_payoff: dict[str, list[dict[str, str]]] = {}
    for mask in range(8):
        key = str(mask)
        live_payoff[key] = [encode_rational(0), encode_rational(0), encode_rational(0)]
        if mask == 0:
            exit_prob[key] = encode_rational(0)
            exit_payoff[key] = [encode_rational(0), encode_rational(0), encode_rational(0)]
        elif mask == 7:
            exit_prob[key] = encode_rational(1)
            exit_payoff[key] = [encode_rational(3), encode_rational(3), encode_rational(3)]
        else:
            exit_prob[key] = encode_rational(Fraction(1, 2))
            exit_payoff[key] = [
                encode_rational(1 if ((mask >> i) & 1) == 1 else 0) for i in range(3)
            ]

    game_def: dict[str, Any] = {
        "family": "absorbing",
        "players": 3,
        "player_names": ["P1", "P2", "P3"],
        "absorbing_table": {
            "exit_prob": exit_prob,
            "exit_payoff": exit_payoff,
            "live_payoff": live_payoff,
        },
        "metadata": {
            "note": (
                "3-player absorbing benchmark; dedicated Lean receipt formalized and "
                "kernel-verified in Uniform.Phase12.BenchmarkReceipts."
            ),
        },
    }
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "three-player-absorbing-proposed",
        "title": (
            "Three-Player Stochastic Absorbing Game Benchmark "
            "(Lean 4.36.0 & Exact Oracle Verified)"
        ),
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "absorbing",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": [encode_rational(3), encode_rational(3), encode_rational(3)],
        "strategy_profile": {
            "kind": "stationary_absorbing",
            "quit_probabilities": [encode_rational(1), encode_rational(1), encode_rational(1)],
        },
        "epsilon": encode_rational(0),
        "max_unilateral_regret": encode_rational(0),
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase12.BenchmarkReceipts",
            "lean_theorems": [
                "Uniform.Phase12.BenchmarkReceipts.threePlayerAbsorbingGame_isUniformEquilibriumPayoff",
                "Uniform.Phase12.BenchmarkReceipts.threePlayerAbsorbingGame_isUniformCorrelatedEquilibriumPayoff",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "Dedicated 3-player absorbing game receipt formalized and kernel-verified in "
                "Uniform.Phase12.BenchmarkReceipts (exact 0 regret at (3, 3, 3), standard axioms "
                "only)."
            ),
        },
    }


def _build_p2_pathwise_spe_benchmark(commit_sha: str) -> dict[str, Any]:
    """P2 pathwise liminf/limsup SPE benchmark entry (extension target of at_most_four)."""
    payoffs = {
        "1": [encode_rational(2), encode_rational(0), encode_rational(3)],
        "2": [encode_rational(3), encode_rational(2), encode_rational(0)],
        "3": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
        "4": [encode_rational(0), encode_rational(3), encode_rational(2)],
        "5": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
        "6": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
        "7": [encode_rational(-1), encode_rational(-1), encode_rational(-1)],
    }
    game_def: dict[str, Any] = {
        "family": "quitting",
        "players": 3,
        "player_names": ["P1", "P2", "P3"],
        "continuation": [encode_rational(0), encode_rational(0), encode_rational(0)],
        "payoffs": payoffs,
        "metadata": {
            "frontier": "P2",
            "open_target": (
                "Pathwise liminf/limsup SPE extension of "
                "Uniform.CardozoQuittingSPE2026.at_most_four"
            ),
            "closed_prerequisites": [
                "Uniform.CardozoQuittingSPE2026.at_most_four",
                "Uniform.Phase7.PlayLaw.cardozo_theorem_one",
            ],
        },
    }
    half = encode_rational(Fraction(1, 2))
    zero = encode_rational(0)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "p2-pathwise-liminf-limsup-spe-3p-target",
        "title": "P2 Pathwise liminf/limsup SPE Benchmark Target (3-Player Quitting Game)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "quitting",
        "payoff_semantics": "pathwise_liminf_limsup_spe",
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
        "p2_bounds": {
            "liminf_lower": [encode_rational(2), encode_rational(1), encode_rational(2)],
            "limsup_upper": [encode_rational(2), encode_rational(1), encode_rational(2)],
        },
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase10.PathwiseSubgameSPE",
            "lean_theorems": [
                "Uniform.Phase10.PathwiseSubgameSPE.quitting_pathwise_eq_expected",
                "Uniform.Phase10.PathwiseSubgameSPE.pathwise_subgame_liminf_limsup_of_isUndiscountedSPE",
                "Uniform.Phase10.PathwiseSubgameSPE.at_most_four_pathwise_subgame_liminf_limsup",
                "Uniform.Phase7.cyclicThreePlayer_delivers_explicit",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "P2 CLOSED in Phase 10: pathwise subgame expectation bounds E[liminf avg_n] and "
                "E[limsup avg_n] under Law p (shiftPlan sigma h) mu are machine-checked in "
                "Uniform.Phase10.PathwiseSubgameSPE for all finite <=4-player quitting games "
                "(instantiating CardozoQuittingSPE2026.at_most_four), alongside the concrete "
                "3-player period-3 witness in Uniform.Phase7.PeriodicCertificate."
            ),
        },
    }


def _build_p4_two_state_non_absorbing_benchmark(commit_sha: str) -> dict[str, Any]:
    """P4 multi-state non-absorbing Mertens-Neyman / Solan-Vieille 2-state Markov seed case."""
    spec = MarkovGameSpec(
        players=2,
        states=("s0", "s1"),
        state_actions={
            "s0": (("A", "B"), ("A", "B")),
            "s1": (("A", "B"), ("A", "B")),
        },
        transitions={
            "s0": {
                (0, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                (0, 1): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                (1, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                (1, 1): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
            },
            "s1": {
                (0, 0): {"s0": Fraction(1, 3), "s1": Fraction(2, 3)},
                (0, 1): {"s0": Fraction(2, 3), "s1": Fraction(1, 3)},
                (1, 0): {"s0": Fraction(2, 3), "s1": Fraction(1, 3)},
                (1, 1): {"s0": Fraction(1, 3), "s1": Fraction(2, 3)},
            },
        },
        stage_rewards={
            "s0": {
                (0, 0): (Fraction(2), Fraction(-2)),
                (0, 1): (Fraction(0), Fraction(0)),
                (1, 0): (Fraction(0), Fraction(0)),
                (1, 1): (Fraction(2), Fraction(-2)),
            },
            "s1": {
                (0, 0): (Fraction(-2), Fraction(2)),
                (0, 1): (Fraction(0), Fraction(0)),
                (1, 0): (Fraction(0), Fraction(0)),
                (1, 1): (Fraction(-2), Fraction(2)),
            },
        },
        player_names=("P1", "P2"),
        discount_mode="average_undiscounted",
        discount_param=None,
        payoff_semantics="expected_average",
        title="P4 Two-State Non-Absorbing Zero-Sum Stochastic Game (Mertens-Neyman Seed)",
    )
    game_def, semantics = from_markov_spec(spec)
    half = encode_rational(Fraction(1, 2))
    zero = encode_rational(0)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "p4-two-state-non-absorbing-mn-seed",
        "title": "P4 Two-State Non-Absorbing Stochastic Game (Mertens-Neyman / Solan-Vieille Seed)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "multi_state_non_absorbing",
        "payoff_semantics": semantics,
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "s0": [zero, zero],
            "s1": [zero, zero],
        },
        "strategy_profile": {
            "kind": "stationary_markov",
            "state_strategies": {
                "s0": [[half, half], [half, half]],
                "s1": [[half, half], [half, half]],
            },
        },
        "epsilon": zero,
        "max_unilateral_regret": zero,
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase10.MertensNeyman1981",
            "lean_theorems": [
                "Uniform.Phase10.MertensNeyman1981.p4TwoStateGame_non_absorbing",
                "Uniform.Phase10.MertensNeyman1981.p4TwoStateGame_hasUniformValue",
                "Uniform.Phase10.SolanVieille2002CE.p4TwoStateGame_isUniformCorrelatedEquilibriumPayoff",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "Phase 10 P4 non-absorbing cyclic benchmark: exact Mertens-Neyman uniform value "
                "(0, 0) and Solan-Vieille uniform correlated equilibrium are machine-checked in "
                "Lean 4.36.0 (Uniform.Phase10.MertensNeyman1981 & SolanVieille2002CE); general "
                "arbitrary-graph non-absorbing existence remains OPEN for Phase 11."
            ),
        },
    }


def _build_p4_two_state_non_absorbing_discounted(commit_sha: str) -> dict[str, Any]:
    """P4 multi-state non-absorbing discounted (lambda = 1/2) Markov benchmark."""
    spec = MarkovGameSpec(
        players=2,
        states=("s0", "s1"),
        state_actions={
            "s0": (("A", "B"), ("A", "B")),
            "s1": (("A", "B"), ("A", "B")),
        },
        transitions={
            "s0": {
                (0, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                (0, 1): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                (1, 0): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
                (1, 1): {"s0": Fraction(1, 2), "s1": Fraction(1, 2)},
            },
            "s1": {
                (0, 0): {"s0": Fraction(1, 3), "s1": Fraction(2, 3)},
                (0, 1): {"s0": Fraction(2, 3), "s1": Fraction(1, 3)},
                (1, 0): {"s0": Fraction(2, 3), "s1": Fraction(1, 3)},
                (1, 1): {"s0": Fraction(1, 3), "s1": Fraction(2, 3)},
            },
        },
        stage_rewards={
            "s0": {
                (0, 0): (Fraction(2), Fraction(-2)),
                (0, 1): (Fraction(0), Fraction(0)),
                (1, 0): (Fraction(0), Fraction(0)),
                (1, 1): (Fraction(2), Fraction(-2)),
            },
            "s1": {
                (0, 0): (Fraction(-2), Fraction(2)),
                (0, 1): (Fraction(0), Fraction(0)),
                (1, 0): (Fraction(0), Fraction(0)),
                (1, 1): (Fraction(-2), Fraction(2)),
            },
        },
        player_names=("P1", "P2"),
        discount_mode="lambda_normalized",
        discount_param=Fraction(1, 2),
        payoff_semantics="discounted_normalized",
        title="P4 Two-State Non-Absorbing Discounted Stochastic Game (lambda=1/2)",
    )
    if not check_non_absorbing_cycles(spec):
        raise RuntimeError("P4 discounted benchmark failed non-absorbing cycle check")
    game_def, semantics = from_markov_spec(spec)
    half = encode_rational(Fraction(1, 2))
    neg_half = encode_rational(Fraction(-1, 2))
    zero = encode_rational(0)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "p4-two-state-non-absorbing-discounted",
        "title": "P4 Two-State Non-Absorbing Stochastic Game (Discounted lambda=1/2)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "multi_state_non_absorbing",
        "payoff_semantics": semantics,
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "s0": [half, neg_half],
            "s1": [neg_half, half],
        },
        "strategy_profile": {
            "kind": "stationary_markov",
            "state_strategies": {
                "s0": [[half, half], [half, half]],
                "s1": [[half, half], [half, half]],
            },
        },
        "epsilon": zero,
        "max_unilateral_regret": zero,
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase10.MertensNeyman1981",
            "lean_theorems": [
                "Uniform.Phase10.MertensNeyman1981.p4TwoStateGame_non_absorbing",
                "Uniform.Phase10.MertensNeyman1981.p4TwoStateGame_discounted_delivers_zero",
                "Uniform.Phase10.MertensNeyman1981.p4TwoStateGame_unnormalized_exact",
                "Uniform.Phase10.MertensNeyman1981.p4TwoStateGame_onePlayerMDP_bellman",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "Phase 10 P4 discounted (lambda=1/2) non-absorbing benchmark: exact zero-regret "
                "discounted equilibrium (1/2, -1/2), 1/lambda unnormalized scaling invariance, "
                "and StochasticBellman fixed point are machine-checked in Lean 4.36.0; general "
                "arbitrary-graph non-absorbing existence remains OPEN for Phase 11."
            ),
        },
    }


def _build_big_match_1968_discounted(commit_sha: str) -> dict[str, Any]:
    """Blackwell-Ferguson (1968) Big Match exact discounted saddle point (lambda = 1/2)."""
    spec = MarkovGameSpec(
        players=2,
        states=("play", "win", "lose"),
        state_actions={
            "play": (("continue", "absorb"), ("left", "right")),
            "win": (("stay",), ("stay",)),
            "lose": (("stay",), ("stay",)),
        },
        transitions={
            "play": {
                (0, 0): {"play": Fraction(1)},
                (0, 1): {"play": Fraction(1)},
                (1, 0): {"lose": Fraction(1)},
                (1, 1): {"win": Fraction(1)},
            },
            "win": {(0, 0): {"win": Fraction(1)}},
            "lose": {(0, 0): {"lose": Fraction(1)}},
        },
        stage_rewards={
            "play": {
                (0, 0): (Fraction(1), Fraction(-1)),
                (0, 1): (Fraction(0), Fraction(0)),
                (1, 0): (Fraction(0), Fraction(0)),
                (1, 1): (Fraction(1), Fraction(-1)),
            },
            "win": {(0, 0): (Fraction(1), Fraction(-1))},
            "lose": {(0, 0): (Fraction(0), Fraction(0))},
        },
        player_names=("P1", "P2"),
        discount_mode="lambda_normalized",
        discount_param=Fraction(1, 2),
        payoff_semantics="discounted_normalized",
        title="Blackwell-Ferguson (1968) Big Match Discounted Saddle Point (lambda=1/2)",
    )
    game_def, semantics = from_markov_spec(spec)
    zero = encode_rational(0)
    one = encode_rational(1)
    neg_one = encode_rational(-1)
    half = encode_rational(Fraction(1, 2))
    neg_half = encode_rational(Fraction(-1, 2))
    one_third = encode_rational(Fraction(1, 3))
    two_thirds = encode_rational(Fraction(2, 3))
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "big-match-1968-discounted-half",
        "title": "Blackwell-Ferguson (1968) Big Match Exact Discounted Equilibrium (lambda=1/2)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "multi_state_non_absorbing",
        "payoff_semantics": semantics,
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "play": [half, neg_half],
            "win": [one, neg_one],
            "lose": [zero, zero],
        },
        "strategy_profile": {
            "kind": "stationary_markov",
            "state_strategies": {
                "play": [[two_thirds, one_third], [half, half]],
                "win": [[one], [one]],
                "lose": [[one], [one]],
            },
        },
        "epsilon": zero,
        "max_unilateral_regret": zero,
        "provenance": {
            "verification_status": "LEAN_VERIFIED",
            "axiom_gate_status": "clean_standard_axioms_only",
            "lean_module": "Uniform.Phase12.BenchmarkReceipts",
            "lean_theorems": [
                "Uniform.Phase12.BenchmarkReceipts.bigMatchGame_isZeroSum",
                "Uniform.Phase12.BenchmarkReceipts.bigMatchGame_shapleyOp_fixed",
                "Uniform.Phase12.BenchmarkReceipts.bigMatchGame_vLam_eq",
                "Uniform.Phase12.BenchmarkReceipts.bigMatchGame_hasUniformValue_half",
                "Uniform.Phase12.BenchmarkReceipts.bigMatchGame_no_optimal_stationary",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "source_citation": (
                "Blackwell & Ferguson (1968), The Big Match, "
                "Annals of Mathematical Statistics 39(1), 159-163"
            ),
            "notes": (
                "Canonical 2-player zero-sum Big Match at lambda=1/2: Shapley saddle point "
                "x(play) = (2/3 continue, 1/3 absorb), y(play) = (1/2, 1/2), value "
                "(1/2, -1/2), exact 0 regret, and Mertens-Neyman uniform value + stationary "
                "impossibility separation are kernel-verified in Uniform.Phase12.BenchmarkReceipts."
            ),
        },
    }


def _build_three_player_positive_recursive_block(commit_sha: str) -> dict[str, Any]:
    """3-player positive-recursive communicating-block benchmark over solved closed core (#5)."""
    transitions: dict[str, dict[tuple[int, ...], dict[str, Fraction]]] = {
        "b0": {},
        "b1": {},
        "c0": {(0, 0, 0): {"c0": Fraction(1)}},
        "c1": {(0, 0, 0): {"c1": Fraction(1)}},
    }
    stage_rewards: dict[str, dict[tuple[int, ...], tuple[Fraction, ...]]] = {
        "b0": {},
        "b1": {},
        "c0": {(0, 0, 0): (Fraction(1), Fraction(1), Fraction(1))},
        "c1": {(0, 0, 0): (Fraction(2), Fraction(2), Fraction(2))},
    }
    for state, other in (("b0", "b1"), ("b1", "b0")):
        for a0 in (0, 1):
            for a1 in (0, 1):
                for a2 in (0, 1):
                    combo = (a0, a1, a2)
                    stage_rewards[state][combo] = (Fraction(0), Fraction(0), Fraction(0))
                    if combo == (0, 0, 0):
                        transitions[state][combo] = {other: Fraction(1)}
                    elif combo == (1, 1, 1):
                        transitions[state][combo] = {"c1": Fraction(1)}
                    else:
                        transitions[state][combo] = {
                            "c0": Fraction(1, 2),
                            other: Fraction(1, 2),
                        }

    spec = MarkovGameSpec(
        players=3,
        states=("b0", "b1", "c0", "c1"),
        state_actions={
            "b0": (("stay", "exit"), ("stay", "exit"), ("stay", "exit")),
            "b1": (("stay", "exit"), ("stay", "exit"), ("stay", "exit")),
            "c0": (("stay",), ("stay",), ("stay",)),
            "c1": (("stay",), ("stay",), ("stay",)),
        },
        transitions=transitions,
        stage_rewards=stage_rewards,
        player_names=("P1", "P2", "P3"),
        discount_mode="average_undiscounted",
        discount_param=None,
        payoff_semantics="expected_average",
        title="Three-Player Positive-Recursive Communicating-Block Insertion Benchmark (#5)",
    )
    game_def, semantics = from_markov_spec(spec)
    zero = encode_rational(0)
    one = encode_rational(1)
    two = encode_rational(2)
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "three-player-positive-recursive-block",
        "title": "Three-Player Positive-Recursive Communicating-Block Benchmark (#5 / Solan 1999)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "multi_state_non_absorbing",
        "payoff_semantics": semantics,
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "b0": [two, two, two],
            "b1": [two, two, two],
            "c0": [one, one, one],
            "c1": [two, two, two],
        },
        "strategy_profile": {
            "kind": "stationary_markov",
            "state_strategies": {
                "b0": [[zero, one], [zero, one], [zero, one]],
                "b1": [[zero, one], [zero, one], [zero, one]],
                "c0": [[one], [one], [one]],
                "c1": [[one], [one], [one]],
            },
        },
        "epsilon": zero,
        "max_unilateral_regret": zero,
        "provenance": {
            "verification_status": "ORACLE_VERIFIED",
            "axiom_gate_status": "oracle_only_unformalized",
            "lean_module": "Uniform.Phase12.Block",
            "lean_theorems": [
                "Uniform.Phase12.collapseClosedSet_equilibrium_of_exitDrift",
                "Uniform.Phase12.threePlayer_positiveRecursive_blockInsertion_of_exitDrift",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "source_citation": (
                "Solan (1999), Three-Player Absorbing Games, "
                "Mathematics of Operations Research 24(3), 669-698; "
                "UNIFORM #5 positive-recursive communicating-block benchmark"
            ),
            "notes": (
                "3-player positive-recursive communicating-block benchmark with zero stage "
                "rewards on communicating block {b0, b1} above nonnegative closed core "
                "{c0, c1}. Exact 0 regret verified by standalone rational Markov oracle; "
                "structurally instantiates the #5 exit-drift insertion theorems in "
                "Uniform.Phase12.Block (not a verbatim payoff table from Solan 1999)."
            ),
        },
    }


def _build_three_player_mesh_period3_worked(commit_sha: str) -> dict[str, Any]:
    """Period-3 (k = 3) quitting-game worked example from tests/test_period3_worked_example.py."""
    payoffs = {
        "1": [encode_rational(2), encode_rational(-1), encode_rational(0)],
        "2": [encode_rational(0), encode_rational(2), encode_rational(-1)],
        "3": [encode_rational(1), encode_rational(1), encode_rational(-2)],
        "4": [encode_rational(-1), encode_rational(0), encode_rational(2)],
        "5": [encode_rational(-2), encode_rational(1), encode_rational(1)],
        "6": [encode_rational(1), encode_rational(-2), encode_rational(1)],
        "7": [encode_rational(-3), encode_rational(-3), encode_rational(-3)],
    }
    game_def: dict[str, Any] = {
        "family": "quitting",
        "players": 3,
        "player_names": ["P1", "P2", "P3"],
        "continuation": [encode_rational(0), encode_rational(0), encode_rational(0)],
        "payoffs": payoffs,
        "metadata": {
            "source_fixture": "examples/three_player_mesh.json",
            "worked_example_test": "tests/test_period3_worked_example.py",
        },
    }
    zero = encode_rational(0)
    one_third = encode_rational(Fraction(1, 3))
    reg = encode_rational(Fraction(89, 57))
    v14 = encode_rational(Fraction(14, 19))
    v3 = encode_rational(Fraction(3, 19))
    v2 = encode_rational(Fraction(2, 19))
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "three-player-mesh-period3-worked",
        "title": "Three-Player Mesh Period-3 (k = 3) Worked Example Oracle",
        "certificate_kind": "epsilon_equilibrium_witness",
        "game_family": "quitting",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": {
            "phase_0": [v14, v3, v2],
            "phase_1": [v2, v14, v3],
            "phase_2": [v3, v2, v14],
        },
        "strategy_profile": {
            "kind": "periodic_quitting",
            "period": 3,
            "phases": [
                [one_third, zero, zero],
                [zero, one_third, zero],
                [zero, zero, one_third],
            ],
        },
        "epsilon": reg,
        "max_unilateral_regret": reg,
        "provenance": {
            "verification_status": "ORACLE_VERIFIED",
            "axiom_gate_status": "oracle_only_unformalized",
            "lean_module": None,
            "lean_theorems": [],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "Period-3 (k = 3) quitting-game worked example over "
                "examples/three_player_mesh.json from tests/test_period3_worked_example.py. "
                "Exact phase values and maximum unilateral regret 89/57 over all 2^3 = 8 "
                "pure period-3 deviations per player verified by independent rational "
                "Gauss-Jordan oracle and uniform_cert."
            ),
        },
    }


def _build_two_player_cycle_mixed_exact(commit_sha: str) -> dict[str, Any]:
    """2-player cyclic quitting game interior mixed equilibrium (2/3, 2/3) with 0 regret."""
    payoffs = {
        "1": [encode_rational(1), encode_rational(-1)],
        "2": [encode_rational(-1), encode_rational(1)],
        "3": [encode_rational(-2), encode_rational(-2)],
    }
    game_def: dict[str, Any] = {
        "family": "quitting",
        "players": 2,
        "player_names": ["P1", "P2"],
        "continuation": [encode_rational(0), encode_rational(0)],
        "payoffs": payoffs,
        "metadata": {
            "source_fixture": "examples/two_player_cycle.json",
            "source_profile": "examples/profiles/two_player_cycle_equilibrium.json",
        },
    }
    zero = encode_rational(0)
    neg_one = encode_rational(-1)
    two_thirds = encode_rational(Fraction(2, 3))
    return {
        "schema_version": "uniform-cert-v1",
        "certificate_id": "two-player-cycle-mixed-exact",
        "title": "Two-Player Cyclic Quitting Game Mixed Equilibrium (2/3, 2/3)",
        "certificate_kind": "exact_equilibrium_witness",
        "game_family": "quitting",
        "payoff_semantics": "expected_average",
        "game_definition": game_def,
        "game_hash_sha256": canonical_game_hash(game_def),
        "value_vector": [neg_one, neg_one],
        "strategy_profile": {
            "kind": "periodic_quitting",
            "period": 1,
            "phases": [[two_thirds, two_thirds]],
        },
        "epsilon": zero,
        "max_unilateral_regret": zero,
        "provenance": {
            "verification_status": "ORACLE_VERIFIED",
            "axiom_gate_status": "oracle_only_unformalized",
            "lean_module": "Uniform.TwoPlayerCycle",
            "lean_theorems": [
                "Uniform.TwoPlayerCycle.certificate_regret_bound",
            ],
            "uniform_git_commit": commit_sha,
            "lean_toolchain": LEAN_TOOLCHAIN,
            "notes": (
                "Exact interior mixed stationary equilibrium (2/3, 2/3) of "
                "examples/two_player_cycle.json delivering (-1, -1) with 0 unilateral regret. "
                "Verified by exact rational oracle; arithmetic summary certificate recorded in "
                "Uniform.TwoPlayerCycle."
            ),
        },
    }


def generate_benchmark_fixtures(commit_sha: str = "0ef41fc") -> Path:
    """Write benchmark-specific certificates and ``benchmarks/manifest.json``."""
    certs_dir = BENCHMARKS_DIR / "certs"
    certs_dir.mkdir(parents=True, exist_ok=True)

    fixtures = [
        (
            "three_player_absorbing_proposed.cert.json",
            _build_three_player_absorbing_proposed(commit_sha),
        ),
        ("p2_pathwise_spe_at_most_four.cert.json", _build_p2_pathwise_spe_benchmark(commit_sha)),
        (
            "p4_two_state_non_absorbing_mn.cert.json",
            _build_p4_two_state_non_absorbing_benchmark(commit_sha),
        ),
        (
            "p4_two_state_non_absorbing_discounted.cert.json",
            _build_p4_two_state_non_absorbing_discounted(commit_sha),
        ),
        (
            "big_match_1968_discounted.cert.json",
            _build_big_match_1968_discounted(commit_sha),
        ),
        (
            "three_player_positive_recursive_block.cert.json",
            _build_three_player_positive_recursive_block(commit_sha),
        ),
        (
            "three_player_mesh_period3_worked.cert.json",
            _build_three_player_mesh_period3_worked(commit_sha),
        ),
        (
            "two_player_cycle_mixed_exact.cert.json",
            _build_two_player_cycle_mixed_exact(commit_sha),
        ),
    ]
    for filename, doc in fixtures:
        res = verify_certificate(doc)
        if not res.ok:
            raise RuntimeError(f"Benchmark fixture {filename} failed verification: {res.errors}")
        (certs_dir / filename).write_text(
            json.dumps(doc, indent=2, sort_keys=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    manifest = {
        "schema_version": "uniform-benchmarks-manifest-v1",
        "lean_toolchain": LEAN_TOOLCHAIN,
        "entries": [
            {
                "id": "solan_vieille_4p_quitting_raw",
                "title": "Solan-Vieille 4-Player Quitting Game (1/4, 1/4) Raw",
                "frontier": "P0/P1 (CLOSED)",
                "certificate_path": "certificates/solan_vieille_4p_quitting.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "128/6475",
            },
            {
                "id": "solan_vieille_4p_quitting_rescaled",
                "title": "Solan-Vieille 4-Player Quitting Game (1/4, 1/4) Rescaled",
                "frontier": "P0/P1 (CLOSED)",
                "certificate_path": "certificates/solan_vieille_4p_quitting_rescaled.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "32/6475",
            },
            {
                "id": "two_player_absorbing_witness",
                "title": "Two-Player Stochastic Absorbing Exact Witness",
                "frontier": "Phase 5 (CLOSED)",
                "certificate_path": "certificates/two_player_absorbing_witness.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "three_player_absorbing_proposed",
                "title": "Three-Player Stochastic Absorbing Game",
                "frontier": "Phase 5 / Receipt CLOSED in Phase 12",
                "certificate_path": "benchmarks/certs/three_player_absorbing_proposed.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "cyclic_3p_period3_witness",
                "title": "Three-Player Period-3 Cyclic Quitting Game",
                "frontier": "P1 (CLOSED)",
                "certificate_path": "certificates/cyclic_3p_period3_witness.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "five_player_spe_nonexistence",
                "title": "Cardozo Five-Player Quitting SPE Nonexistence",
                "frontier": "Phase 6 (CLOSED)",
                "certificate_path": "certificates/five_player_spe_nonexistence.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": None,
            },
            {
                "id": "p2_pathwise_spe_at_most_four",
                "title": "P2 Pathwise liminf/limsup SPE Extension Target",
                "frontier": "P2 (CLOSED in Phase 10)",
                "certificate_path": "benchmarks/certs/p2_pathwise_spe_at_most_four.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "p4_two_state_non_absorbing_mn",
                "title": "P4 Two-State Non-Absorbing Mertens-Neyman Seed (Average)",
                "frontier": "P4 Mertens-Neyman (General Finite Zero-Sum CLOSED in Phase 11)",
                "certificate_path": "benchmarks/certs/p4_two_state_non_absorbing_mn.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "p4_two_state_non_absorbing_discounted",
                "title": "P4 Two-State Non-Absorbing Stochastic Game (Discounted lambda=1/2)",
                "frontier": "P4 Mertens-Neyman & 1/lambda Guard (CLOSED in Phase 11)",
                "certificate_path": (
                    "benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json"
                ),
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "p5_sturm_3p_irrational",
                "title": "P5 Sturm-Certified 3-Player Golden-Ratio Exact Equilibrium",
                "frontier": "P5 (Sturm Soundness & 3p NFG Receipt CLOSED in Phase 12)",
                "certificate_path": "certificates/p5_sturm_3p_irrational.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "p5_sturm_solan_vieille_exact",
                "title": "P5 Sturm-Certified Exact Algebraic Solan-Vieille Period-2 Witness",
                "frontier": "P5 (CLOSED in Phase 10)",
                "certificate_path": "certificates/p5_sturm_solan_vieille_exact.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "big_match_1968_discounted",
                "title": "Blackwell-Ferguson (1968) Big Match Discounted Saddle Point (lambda=1/2)",
                "frontier": "Phase 12 / Bench-100 #12 (LEAN_VERIFIED)",
                "certificate_path": "benchmarks/certs/big_match_1968_discounted.cert.json",
                "lean_status": "LEAN_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "three_player_positive_recursive_block",
                "title": (
                    "Three-Player Positive-Recursive Communicating-Block Benchmark "
                    "(Solan 1999 / #5)"
                ),
                "frontier": "Wave 4 #5 Block.lean / Bench-100 #13 (ORACLE_VERIFIED)",
                "certificate_path": (
                    "benchmarks/certs/three_player_positive_recursive_block.cert.json"
                ),
                "lean_status": "ORACLE_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
            {
                "id": "three_player_mesh_period3_worked",
                "title": "Three-Player Mesh Period-3 (k = 3) Worked Example Oracle",
                "frontier": "Wave 4 Period-3 Oracle / Bench-100 #14 (ORACLE_VERIFIED)",
                "certificate_path": "benchmarks/certs/three_player_mesh_period3_worked.cert.json",
                "lean_status": "ORACLE_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "89/57",
            },
            {
                "id": "two_player_cycle_mixed_exact",
                "title": "Two-Player Cyclic Quitting Game Mixed Equilibrium (2/3, 2/3)",
                "frontier": "Wave 4 Exact Quitting / Bench-100 #15 (ORACLE_VERIFIED)",
                "certificate_path": "benchmarks/certs/two_player_cycle_mixed_exact.cert.json",
                "lean_status": "ORACLE_VERIFIED",
                "oracle_status": "ORACLE_VERIFIED",
                "expected_regret": "0",
            },
        ],
    }
    DEFAULT_MANIFEST.write_text(
        json.dumps(manifest, indent=2, sort_keys=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    return DEFAULT_MANIFEST


def _lean_module_file(module_name: str) -> Path:
    parts = module_name.split(".")
    return LEAN_ROOT.joinpath(*parts).with_suffix(".lean")


def _check_lean_provenance(cert: dict[str, Any], manifest_lean_status: str) -> list[str]:
    """Verify honest Lean provenance consistency against checked-in ``lean/Uniform`` files."""
    errors: list[str] = []
    prov = cert.get("provenance")
    if not isinstance(prov, dict):
        return ["missing provenance object"]
    cert_status = prov.get("verification_status")

    if manifest_lean_status == "LEAN_VERIFIED" and cert_status != "LEAN_VERIFIED":
        errors.append(
            f"manifest claims LEAN_VERIFIED but certificate provenance is {cert_status!r}"
        )
    if cert_status == "LEAN_VERIFIED" and manifest_lean_status != "LEAN_VERIFIED":
        errors.append(
            f"certificate claims LEAN_VERIFIED but manifest lean_status is {manifest_lean_status!r}"
        )

    lean_mod = prov.get("lean_module")
    lean_thms = prov.get("lean_theorems") or []

    if cert_status == "LEAN_VERIFIED":
        if not isinstance(lean_mod, str) or not lean_mod:
            errors.append("LEAN_VERIFIED certificate missing lean_module")
        else:
            mod_path = _lean_module_file(lean_mod)
            if not mod_path.is_file():
                errors.append(f"cited lean_module {lean_mod!r} file not found: {mod_path}")
        if not lean_thms:
            errors.append("LEAN_VERIFIED certificate must list at least one lean_theorem")

    # Even for partial Lean citations (e.g., P5 SturmCert theorems on an ORACLE_VERIFIED cert),
    # verify every cited module and theorem identifier genuinely exists in lean/Uniform/.
    if isinstance(lean_mod, str) and lean_mod:
        mod_path = _lean_module_file(lean_mod)
        if not mod_path.is_file():
            errors.append(f"cited lean_module {lean_mod!r} file not found: {mod_path}")

    if lean_thms:
        all_lean_text = "\n".join(
            p.read_text(encoding="utf-8") for p in sorted((LEAN_ROOT / "Uniform").rglob("*.lean"))
        )
        for fq_name in lean_thms:
            short_name = str(fq_name).split(".")[-1]
            if not re.search(
                rf"\b(?:theorem|lemma|def)\s+{re.escape(short_name)}\b", all_lean_text
            ):
                errors.append(f"cited Lean declaration '{fq_name}' not found under lean/Uniform/")
    return errors


def run_benchmarks(manifest_path: Path = DEFAULT_MANIFEST) -> dict[str, Any]:
    """Validate every benchmark entry in ``manifest_path`` and return deterministic summary."""
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    entries = manifest.get("entries")
    if not isinstance(entries, list) or not entries:
        raise ValueError("manifest.json must contain a non-empty 'entries' list")

    rows: list[dict[str, Any]] = []
    all_ok = True
    for entry in entries:
        entry_id = str(entry["id"])
        cert_rel = str(entry["certificate_path"])
        cert_path = REPO_ROOT / cert_rel
        lean_status = str(entry["lean_status"])
        oracle_status = str(entry["oracle_status"])
        expected_regret = entry.get("expected_regret")

        errors: list[str] = []
        if lean_status not in VALID_PROVENANCE_LABELS:
            errors.append(f"invalid lean_status: {lean_status!r}")
        if oracle_status not in VALID_PROVENANCE_LABELS:
            errors.append(f"invalid oracle_status: {oracle_status!r}")

        if not cert_path.is_file():
            errors.append(f"certificate file not found: {cert_rel}")
            res_dict: dict[str, Any] = {}
        else:
            res = verify_certificate_file(cert_path)
            res_dict = res.to_dict()
            if not res.ok:
                errors.extend(res.errors)
            if expected_regret is not None and res.computed_max_regret != expected_regret:
                errors.append(
                    f"expected_regret={expected_regret!r} != computed={res.computed_max_regret!r}"
                )
            cert_doc = json.loads(cert_path.read_text(encoding="utf-8"))
            errors.extend(_check_lean_provenance(cert_doc, lean_status))

        entry_ok = not errors
        if not entry_ok:
            all_ok = False
        rows.append(
            {
                "id": entry_id,
                "title": str(entry["title"]),
                "frontier": str(entry["frontier"]),
                "certificate_path": cert_rel,
                "game_family": res_dict.get("game_family", "<unknown>"),
                "payoff_semantics": res_dict.get("payoff_semantics", "<unknown>"),
                "certificate_kind": res_dict.get("certificate_kind", "<unknown>"),
                "lean_status": lean_status,
                "oracle_status": oracle_status,
                "computed_max_regret": res_dict.get("computed_max_regret"),
                "declared_epsilon": res_dict.get("declared_epsilon"),
                "ok": entry_ok,
                "status": "PASS" if entry_ok else "FAIL",
                "errors": errors,
            }
        )

    return {
        "schema": "uniform.benchmark_report.v1",
        "manifest": str(manifest_path.relative_to(REPO_ROOT)).replace("\\", "/"),
        "ok": all_ok,
        "status": "PASS" if all_ok else "FAIL",
        "total": len(rows),
        "passed": sum(1 for r in rows if r["ok"]),
        "failed": sum(1 for r in rows if not r["ok"]),
        "entries": rows,
    }


def render_markdown_table(report: dict[str, Any]) -> str:
    lines = [
        "# UNIFORM Phase 8 Benchmark Verification Summary",
        "",
        f"Overall status: **{report['status']}** ({report['passed']}/{report['total']} passed)",
        "",
        "| Benchmark ID | Family | Semantics | Regret | Lean Status | Oracle Status | Check |",
        "| :--- | :--- | :--- | :--- | :---: | :---: | :---: |",
    ]
    for r in report["entries"]:
        reg = (
            r["computed_max_regret"]
            if r["computed_max_regret"] is not None
            else "N/A (nonexistence)"
        )
        lines.append(
            f"| `{r['id']}` | `{r['game_family']}` | `{r['payoff_semantics']}` | "
            f"`{reg}` | `{r['lean_status']}` | `{r['oracle_status']}` | **{r['status']}** |"
        )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    parser.add_argument(
        "--generate", action="store_true", help="Regenerate benchmark fixtures & manifest."
    )
    parser.add_argument("--json", dest="json_output", action="store_true")
    parser.add_argument("--markdown", action="store_true")
    parser.add_argument("--write-report", type=Path, default=None)
    args = parser.parse_args(argv)

    if args.generate:
        generate_benchmark_fixtures()

    report = run_benchmarks(args.manifest)
    if args.write_report is not None:
        args.write_report.parent.mkdir(parents=True, exist_ok=True)
        args.write_report.write_text(render_markdown_table(report), encoding="utf-8", newline="\n")

    if args.json_output:
        print(json.dumps(report, indent=2, sort_keys=True))
    elif args.markdown:
        print(render_markdown_table(report), end="")
    else:
        print(render_markdown_table(report), end="")
        if not report["ok"]:
            for r in report["entries"]:
                if not r["ok"]:
                    print(f"FAIL {r['id']}: {r['errors']}", file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
