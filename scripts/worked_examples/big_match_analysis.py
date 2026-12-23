"""Exact rational analysis of The Big Match (Blackwell & Ferguson, 1968).

Citation:
    D. Blackwell and T. S. Ferguson, "The Big Match",
    The Annals of Mathematical Statistics 39(1), pp. 159-163, 1968.
    DOI: 10.1214/aoms/1177698513

Conventions:
    - Player 1 (index 0): action 0 = continue, action 1 = quit.
    - Player 2 (index 1): action 0 = col 0, action 1 = col 1.
    - Zero-sum payoff pair (r, -r) with r in {0, 1} subset [-1, 1]
      (affinely equivalent to constant-sum-1 (r, 1 - r)).
    - 0-indexed stages t = 0, 1, 2, ...
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from uniform_lab.io import load_stochastic_game
from uniform_lab.stochastic import StationaryProfile, StochasticGame

REPO_ROOT = Path(__file__).resolve().parents[2]
BIG_MATCH_PATH = REPO_ROOT / "examples" / "worked_examples" / "big_match_1968.json"
VALUE = Fraction(1, 2)


def load_big_match_game() -> StochasticGame:
    """Load the 3-state stochastic-game encoding of Big Match."""

    return load_stochastic_game(BIG_MATCH_PATH)


def make_stationary_profile(p_quit: Fraction, q_col1: Fraction) -> StationaryProfile:
    """Build a 3-state stationary profile where P1 quits with p_quit and P2 plays 1 with q_col1."""

    if not (0 <= p_quit <= 1 and 0 <= q_col1 <= 1):
        raise ValueError("probabilities must lie in [0, 1]")
    p1 = (1 - p_quit, p_quit)
    p2 = (1 - q_col1, q_col1)
    dummy = (Fraction(1), Fraction(0))
    return ((p1, p2), (dummy, dummy), (dummy, dummy))


def discounted_payoff_stationary(p_quit: Fraction, q_col1: Fraction, lam: Fraction) -> Fraction:
    """Exact lambda-discounted payoff to Player 1 in state 0 (discount factor delta = 1 - lam).

    Convention: V_lam = lam * sum_{t=0}^infty (1 - lam)^t E[X_t].
    """

    if not (0 < lam < 1):
        raise ValueError("lam must lie in (0, 1)")
    if not (0 <= p_quit <= 1 and 0 <= q_col1 <= 1):
        raise ValueError("probabilities must lie in [0, 1]")
    numerator = (1 - p_quit) * lam * (1 - q_col1) + p_quit * q_col1
    denominator = lam + p_quit * (1 - lam)
    return numerator / denominator


def discounted_optimal_p(lam: Fraction) -> Fraction:
    """Unique stationary optimal quit probability for Player 1 in the lambda-discounted game."""

    if not (0 < lam < 1):
        raise ValueError("lam must lie in (0, 1)")
    return lam / (1 + lam)


def finite_horizon_payoff_stationary(p_quit: Fraction, a2: int, horizon: int) -> Fraction:
    """Exact T-stage Cesaro payoff of stationary P1 (quit prob p_quit) vs pure P2 (a2 in {0, 1})."""

    if horizon <= 0:
        raise ValueError("horizon must be positive")
    if a2 not in (0, 1):
        raise ValueError("a2 must be 0 or 1")
    if not (0 <= p_quit <= 1):
        raise ValueError("p_quit must lie in [0, 1]")
    if p_quit == 0:
        return Fraction(1) if a2 == 0 else Fraction(0)
    surv = 1 - p_quit
    # sum_{t=0}^{T-1} (1 - p)^{t+1} = (1 - p) * (1 - (1 - p)^T) / p
    mean_survival = surv * (1 - surv**horizon) / (p_quit * horizon)
    return mean_survival if a2 == 0 else 1 - mean_survival


@dataclass(frozen=True)
class StationarySuboptimalityRow:
    p_quit: Fraction
    punishing_a2: int
    asymptotic_payoff: Fraction
    payoff_T10: Fraction
    payoff_T100: Fraction
    payoff_lam_1_10: Fraction
    payoff_lam_1_100: Fraction


def stationary_suboptimality_row(p_quit: Fraction) -> StationarySuboptimalityRow:
    """Evaluate stationary P1 quit probability p_quit against its optimal pure P2 counter."""

    punishing_a2 = 1 if p_quit == 0 else 0
    q = Fraction(punishing_a2)
    return StationarySuboptimalityRow(
        p_quit=p_quit,
        punishing_a2=punishing_a2,
        asymptotic_payoff=Fraction(0),
        payoff_T10=finite_horizon_payoff_stationary(p_quit, punishing_a2, 10),
        payoff_T100=finite_horizon_payoff_stationary(p_quit, punishing_a2, 100),
        payoff_lam_1_10=discounted_payoff_stationary(p_quit, q, Fraction(1, 10)),
        payoff_lam_1_100=discounted_payoff_stationary(p_quit, q, Fraction(1, 100)),
    )


def blackwell_ferguson_quit_prob(counter_m: int) -> Fraction:
    """Blackwell-Ferguson (1968) quit probability q(m) = 1 / m^2 for m = N + 1 + c0 - c1 >= 1."""

    if counter_m < 1:
        raise ValueError("counter_m must be at least 1")
    return Fraction(1, counter_m * counter_m)


def bf_payoff_against_sequence(param_n: int, p2_actions: Sequence[int]) -> Fraction:
    """Exact T-stage Cesaro payoff of the BF(N) counting strategy vs a deterministic P2 sequence."""

    if param_n < 1:
        raise ValueError("param_n must be >= 1")
    horizon = len(p2_actions)
    if horizon == 0:
        raise ValueError("p2_actions must be non-empty")

    prob_active = Fraction(1)
    prob_abs_1 = Fraction(0)
    counter_m = param_n + 1
    total_expected_payoff = Fraction(0)

    for action in p2_actions:
        if action not in (0, 1):
            raise ValueError(f"invalid P2 action {action!r}")
        if prob_active > 0:
            q_quit = blackwell_ferguson_quit_prob(counter_m)
            if action == 0:
                stage_active_reward = prob_active * (1 - q_quit)
                prob_active = prob_active * (1 - q_quit)
                counter_m += 1
            else:
                prob_abs_1 += prob_active * q_quit
                stage_active_reward = Fraction(0)
                prob_active = prob_active * (1 - q_quit)
                counter_m -= 1
            total_expected_payoff += prob_abs_1 + stage_active_reward
        else:
            total_expected_payoff += prob_abs_1

    return total_expected_payoff / horizon


def bf_exact_worst_case_horizon_payoff(param_n: int, horizon: int) -> Fraction:
    """Exact worst-case T-stage Cesaro payoff of BF(N) over ALL history-dependent P2 strategies."""

    if param_n < 1 or horizon < 1:
        raise ValueError("param_n and horizon must be >= 1")

    # dp[m] holds the minimum expected cumulative payoff over `rem` remaining stages from counter m.
    # For rem = 0, every dp[m] = 0.
    max_m = param_n + 1 + horizon
    dp: dict[int, Fraction] = {m: Fraction(0) for m in range(1, max_m + 2)}

    for rem in range(1, horizon + 1):
        new_dp: dict[int, Fraction] = {}
        for m in range(1, param_n + 1 + (horizon - rem) + 1):
            q = blackwell_ferguson_quit_prob(m)
            payoff_a0 = (1 - q) * (1 + dp[m + 1])
            payoff_a1 = q * rem + ((1 - q) * dp[m - 1] if m > 1 else Fraction(0))
            new_dp[m] = min(payoff_a0, payoff_a1)
        dp = new_dp

    return dp[param_n + 1] / horizon


def bf_limiting_guarantee(param_n: int) -> Fraction:
    """Exact Blackwell-Ferguson (1968) Theorem 1 limiting guarantee N / (2*(N + 1))."""

    if param_n < 1:
        raise ValueError("param_n must be >= 1")
    return Fraction(param_n, 2 * (param_n + 1))


def bf_limiting_payoff_all_zeros(param_n: int) -> Fraction:
    """Exact limiting payoff of BF(N) against P2 = pure 0: prod_{m=N+1}^infty (1 - 1/m^2)."""

    if param_n < 1:
        raise ValueError("param_n must be >= 1")
    return Fraction(param_n, param_n + 1)


def bf_limiting_payoff_all_ones(param_n: int) -> Fraction:
    """Exact limiting payoff of BF(N) against P2 = pure 1 (absorbs at 1* by stage N)."""

    if param_n < 1:
        raise ValueError("param_n must be >= 1")
    return Fraction(1)


def main() -> None:
    game = load_big_match_game()
    print("=== The Big Match (Blackwell & Ferguson, 1968) ===")
    print(f"Loaded stochastic game: states={game.states}, action_counts={game.action_counts}")
    print(f"Exact uniform & discounted value: {VALUE}\n")

    print("-- Discounted optimal stationary strategy p*(lam) = lam / (1 + lam) --")
    for lam in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 100)):
        p_opt = discounted_optimal_p(lam)
        prof = make_stationary_profile(p_opt, Fraction(1, 2))
        v_engine = game.discounted_values(prof, 1 - lam)[0][0]
        v0 = discounted_payoff_stationary(p_opt, Fraction(0), lam)
        v1 = discounted_payoff_stationary(p_opt, Fraction(1), lam)
        print(
            f"  lam={lam}: p*={p_opt}, V_lam(p*,0)={v0}, V_lam(p*,1)={v1}, "
            f"StochasticGame engine={v_engine}"
        )

    print("\n-- Stationary P1 suboptimality (exact Fraction) --")
    print(
        f"{'p_quit':>8} | {'P2 a2':>5} | {'lim':>4} | {'V_T=10':>12} | "
        f"{'V_T=100':>12} | {'V_lam=1/10':>12} | {'V_lam=1/100':>12}"
    )
    for p in (Fraction(0), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(1)):
        row = stationary_suboptimality_row(p)
        print(
            f"{str(row.p_quit):>8} | {row.punishing_a2:>5} | {str(row.asymptotic_payoff):>4} | "
            f"{float(row.payoff_T10):>12.6f} | {float(row.payoff_T100):>12.6f} | "
            f"{str(row.payoff_lam_1_10):>12} | {str(row.payoff_lam_1_100):>12}"
        )

    print("\n-- Blackwell-Ferguson counting strategy BF(N) --")
    print(
        f"{'N':>3} | {'lim guar N/(2N+2)':>18} | {'vs 0^inf':>8} | {'vs 1^inf':>8} | "
        f"{'DP worst T=10':>14} | {'DP worst T=20':>14} | {'vs (1,0)^10':>14}"
    )
    for n in (1, 2, 4, 9):
        guar = bf_limiting_guarantee(n)
        v0_inf = bf_limiting_payoff_all_zeros(n)
        v1_inf = bf_limiting_payoff_all_ones(n)
        dp10 = bf_exact_worst_case_horizon_payoff(n, 10)
        dp20 = bf_exact_worst_case_horizon_payoff(n, 20)
        alt20 = bf_payoff_against_sequence(n, [1, 0] * 10)
        print(
            f"{n:>3} | {str(guar):>8} ({float(guar):.4f}) | {str(v0_inf):>8} | "
            f"{str(v1_inf):>8} | {float(dp10):>14.6f} | {float(dp20):>14.6f} | "
            f"{float(alt20):>14.6f}"
        )


if __name__ == "__main__":
    main()
