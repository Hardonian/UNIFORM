"""Exact T0(eps) and lambda0(eps) threshold tables for Solan-Vieille (2002).

Compares three symmetric period-2 profiles q0 = (x, 0, z, 0), q1 = (0, x, 0, z)
on examples/solan_vieille_2002.json (B = 4 raw, 1/4-rescaled into B = 1):
    1. (x, z) = (1/4, 1/4)
    2. (x, z) = (1/4, 4/15)
    3. 16-digit rational approximation of the exact algebraic period-2 root
       (examples/profiles/solan_vieille_period2_rational_approx.json)

All arithmetic uses exact Python fractions.Fraction with 0-indexed stages t : N.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from uniform_lab.io import load_json, load_quitting_game
from uniform_lab.quitting import QuittingGame, normalize_profile, periodic_regret_certificate

REPO_ROOT = Path(__file__).resolve().parents[2]
SV02_GAME_PATH = REPO_ROOT / "examples" / "solan_vieille_2002.json"
SV02_APPROX_PATH = (
    REPO_ROOT / "examples" / "profiles" / "solan_vieille_period2_rational_approx.json"
)

TARGET_EPSILONS: tuple[Fraction, ...] = (
    Fraction(1, 10),
    Fraction(1, 20),
    Fraction(1, 50),
    Fraction(1, 100),
    Fraction(1, 200),
    Fraction(1, 1000),
)


def ceil_fraction(value: Fraction) -> int:
    """Exact integer ceiling ceil(value) for a positive Fraction."""

    if value <= 0:
        raise ValueError("value must be positive")
    return (value.numerator + value.denominator - 1) // value.denominator


@dataclass(frozen=True)
class ProfileThresholdSummary:
    name: str
    x: Fraction
    z: Fraction
    bound_b: Fraction
    regret: Fraction
    stage_survival: Fraction
    rho_on: Fraction
    rho_dev_p12: Fraction
    rho_dev_p34: Fraction
    rho_dev_max: Fraction
    c_on_cycle: Fraction
    c_off_cycle: Fraction
    c_cycle: Fraction
    c_on_stage_2b: Fraction
    c_off_stage_2b: Fraction
    c_stage_2b: Fraction
    c_stage_g0: Fraction


@dataclass(frozen=True)
class EpsilonThresholdRow:
    eps: Fraction
    feasible: bool
    slack: Fraction | None
    t0_cycle: int | None
    t0_stage_2b: int | None
    t0_stage_g0: int | None
    lam0_cycle: Fraction | None
    delta0_cycle: Fraction | None
    lam0_stage_2b: Fraction | None
    delta0_stage_2b: Fraction | None


def load_sv02_profiles() -> tuple[tuple[str, Fraction, Fraction], ...]:
    """Return the three (name, x, z) period-2 profiles for Solan-Vieille (2002)."""

    approx_data = load_json(SV02_APPROX_PATH)
    phase0 = approx_data["profile"][0]
    x_approx = Fraction(phase0[0])
    z_approx = Fraction(phase0[2])
    return (
        ("(1/4, 1/4)", Fraction(1, 4), Fraction(1, 4)),
        ("(1/4, 4/15)", Fraction(1, 4), Fraction(4, 15)),
        ("16-digit approx", x_approx, z_approx),
    )


def analyze_profile(
    game: QuittingGame,
    name: str,
    x: Fraction,
    z: Fraction,
    *,
    bound_b: Fraction = Fraction(1),
) -> ProfileThresholdSummary:
    """Compute exact regret and Cesaro/Abel tail constants for (x, z) at payoff bound B.

    The raw Solan-Vieille game has B = 4; rescaling by 1/4 gives B = 1.
    """

    if bound_b not in (Fraction(1), Fraction(4)):
        raise ValueError("bound_b must be 1 (rescaled) or 4 (raw)")
    scale = bound_b / Fraction(4)

    profile = normalize_profile(game, [[x, 0, z, 0], [0, x, 0, z]])
    cert = periodic_regret_certificate(game, profile)
    regret = cert.maximum_regret * scale

    stage_survival = (1 - x) * (1 - z)
    rho_on = stage_survival * stage_survival

    # Opponent-only 2-stage cycle survivals when player i plays always-continue:
    # - P1 (i=0): s_{-0}(0)=1-z, s_{-0}(1)=s  => rho_{dev,0} = (1-z)*s
    # - P2 (i=1): s_{-1}(0)=s,   s_{-1}(1)=1-z => rho_{dev,1} = (1-z)*s
    # - P3 (i=2): s_{-2}(0)=1-x, s_{-2}(1)=s  => rho_{dev,2} = (1-x)*s
    # - P4 (i=3): s_{-3}(0)=s,   s_{-3}(1)=1-x => rho_{dev,3} = (1-x)*s
    rho_dev_p12 = (1 - z) * stage_survival
    rho_dev_p34 = (1 - x) * stage_survival
    rho_dev_max = max(rho_dev_p12, rho_dev_p34)

    # Canonical Phase-3 2-stage cycle bound:
    # |X_t - X_inf| <= 2B and Pr(tau >= t) <= rho^floor(t/2).
    c_on_cycle = 4 * bound_b / (1 - rho_on)
    c_off_cycle = 4 * bound_b / (1 - rho_dev_max)
    c_cycle = c_on_cycle + c_off_cycle

    # Tighter exact per-stage geometric sum (still using general 2B):
    # - On-path: sum_{t>=0} s^t = 1 / (1 - s)
    # - Off-path for player i: sum_{t>=0} Pr(tau >= t) <= (1 + s_{-i}(0, cont)) / (1 - rho_{dev, i})
    c_on_stage_2b = 2 * bound_b / (1 - stage_survival)
    off_sums = (
        (1 + (1 - z)) / (1 - rho_dev_p12),  # P1
        (1 + stage_survival) / (1 - rho_dev_p12),  # P2
        (1 + (1 - x)) / (1 - rho_dev_p34),  # P3
        (1 + stage_survival) / (1 - rho_dev_p34),  # P4
    )
    c_off_stage_2b = 2 * bound_b * max(off_sums)
    c_stage_2b = c_on_stage_2b + c_off_stage_2b

    # Further tightening using g = (0, 0, 0, 0) in Solan-Vieille (|0 - v| <= B instead of 2B):
    c_stage_g0 = c_stage_2b / 2

    return ProfileThresholdSummary(
        name=name,
        x=x,
        z=z,
        bound_b=bound_b,
        regret=regret,
        stage_survival=stage_survival,
        rho_on=rho_on,
        rho_dev_p12=rho_dev_p12,
        rho_dev_p34=rho_dev_p34,
        rho_dev_max=rho_dev_max,
        c_on_cycle=c_on_cycle,
        c_off_cycle=c_off_cycle,
        c_cycle=c_cycle,
        c_on_stage_2b=c_on_stage_2b,
        c_off_stage_2b=c_off_stage_2b,
        c_stage_2b=c_stage_2b,
        c_stage_g0=c_stage_g0,
    )


def exact_discounted_cycle_tail(summary: ProfileThresholdSummary, lam: Fraction) -> Fraction:
    """Exact discounted geometric tail for the 2-stage cycle bound at discount step lam = 1 - delta.

    Uses the exact 0-indexed identity:
        lam * sum_{t>=0} (1 - lam)^t * rho^floor(t/2) = lam*(2 - lam) / (1 - rho*(1 - lam)^2).
    """

    if not (0 < lam < 1):
        raise ValueError("lam must lie in (0, 1)")
    u = (1 - lam) * (1 - lam)
    num = lam * (2 - lam)  # equals 1 - u
    on_term = 2 * summary.bound_b * num / (1 - summary.rho_on * u)
    off_term = 2 * summary.bound_b * num / (1 - summary.rho_dev_max * u)
    return on_term + off_term


def compute_threshold_row(summary: ProfileThresholdSummary, eps: Fraction) -> EpsilonThresholdRow:
    """Compute exact T0(eps) and lambda0(eps) / delta0(eps) for a single target eps."""

    if eps <= summary.regret:
        return EpsilonThresholdRow(
            eps=eps,
            feasible=False,
            slack=None,
            t0_cycle=None,
            t0_stage_2b=None,
            t0_stage_g0=None,
            lam0_cycle=None,
            delta0_cycle=None,
            lam0_stage_2b=None,
            delta0_stage_2b=None,
        )

    slack = eps - summary.regret
    t0_cycle = ceil_fraction(summary.c_cycle / slack)
    t0_stage_2b = ceil_fraction(summary.c_stage_2b / slack)
    t0_stage_g0 = ceil_fraction(summary.c_stage_g0 / slack)

    # Linear Abel bound: regret + C * lam <= eps  <=>  lam <= (eps - regret) / C.
    # For lam in (0, 1), exact_discounted_cycle_tail(lam) < c_cycle * lam strictly.
    lam0_cycle = slack / summary.c_cycle
    delta0_cycle = 1 - lam0_cycle
    lam0_stage_2b = slack / summary.c_stage_2b
    delta0_stage_2b = 1 - lam0_stage_2b

    return EpsilonThresholdRow(
        eps=eps,
        feasible=True,
        slack=slack,
        t0_cycle=t0_cycle,
        t0_stage_2b=t0_stage_2b,
        t0_stage_g0=t0_stage_g0,
        lam0_cycle=lam0_cycle,
        delta0_cycle=delta0_cycle,
        lam0_stage_2b=lam0_stage_2b,
        delta0_stage_2b=delta0_stage_2b,
    )


def _fmt_frac(val: Fraction, *, max_digits: int = 16) -> str:
    text = str(val)
    if len(text) <= max_digits:
        return f"{text} ({float(val):.6g})"
    return f"{float(val):.6e}"


def main() -> None:
    game = load_quitting_game(SV02_GAME_PATH)
    profiles = load_sv02_profiles()

    scales = (
        ("Rescaled B = 1 ([-1, 1])", Fraction(1)),
        ("Raw B = 4", Fraction(4)),
    )
    for bound_label, bound_b in scales:
        print(f"=== Solan-Vieille (2002) Convergence Thresholds: {bound_label} ===")
        for name, x, z in profiles:
            s = analyze_profile(game, name, x, z, bound_b=bound_b)
            print(f"\nProfile: {name}")
            print(f"  regret       = {_fmt_frac(s.regret)}")
            print(f"  s, rho_on    = {_fmt_frac(s.stage_survival)}, {_fmt_frac(s.rho_on)}")
            print(f"  rho_dev_max  = {_fmt_frac(s.rho_dev_max)}")
            print(
                f"  C_cycle      = {_fmt_frac(s.c_cycle)} "
                f"[on={_fmt_frac(s.c_on_cycle)}, off={_fmt_frac(s.c_off_cycle)}]"
            )
            print(
                f"  C_stage_2B   = {_fmt_frac(s.c_stage_2b)} "
                f"[on={_fmt_frac(s.c_on_stage_2b)}, off={_fmt_frac(s.c_off_stage_2b)}]"
            )
            print(f"  C_stage_g0   = {_fmt_frac(s.c_stage_g0)}")
            print(
                f"  {'eps':>7} | {'T0(cycle)':>10} | {'T0(stage2B)':>11} | "
                f"{'T0(g=0)':>8} | {'lam0(cycle)':>18} | {'delta0(cycle)':>14}"
            )
            for eps in TARGET_EPSILONS:
                row = compute_threshold_row(s, eps)
                if not row.feasible:
                    print(
                        f"  {str(eps):>7} | {'N/A':>10} | {'N/A':>11} | "
                        f"{'N/A':>8} | {'N/A':>18} | {'N/A':>14}"
                    )
                else:
                    assert row.t0_cycle is not None
                    assert row.t0_stage_2b is not None
                    assert row.t0_stage_g0 is not None
                    assert row.lam0_cycle is not None
                    assert row.delta0_cycle is not None
                    lam_str = (
                        str(row.lam0_cycle)
                        if len(str(row.lam0_cycle)) <= 18
                        else f"{float(row.lam0_cycle):.6e}"
                    )
                    print(
                        f"  {str(eps):>7} | {row.t0_cycle:>10} | {row.t0_stage_2b:>11} | "
                        f"{row.t0_stage_g0:>8} | {lam_str:>18} | {float(row.delta0_cycle):>14.10f}"
                    )
        print()


if __name__ == "__main__":
    main()
