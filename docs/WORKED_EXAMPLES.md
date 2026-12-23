# Worked Examples & Verification Hub

This page is the researcher entry point to UNIFORM Lab's worked examples, exact verification records, and downstream formalization specifications. Every entry below carries an explicit **Scope** tag distinguishing exact Python arithmetic, Lean 4 kernel-checked arithmetic certificates, and uncompiled design sketches.

## Index

| Example / Document | Primary Source | Machine-Readable Fixture / Artifacts | Scope | Reproduce Command |
| :--- | :--- | :--- | :--- | :--- |
| **Solan–Vieille (2002) Period-2 Witnesses & Axiom Audit** | Solan & Vieille, *IJGT* 31(3), pp. 365–381, Vol. 31 2002/2003, Fig. 2, p. 370 | [solan_vieille_2002.json](../examples/solan_vieille_2002.json) · [VERIFICATION_SOLAN_VIEILLE_2026-12-18.md](VERIFICATION_SOLAN_VIEILLE_2026-12-18.md) | **Exact Python `Fraction`/Sturm** + **Lean 4 kernel-checked** *(arithmetic regret bounds only; axioms `⊆ {propext, Classical.choice, Quot.sound}`)* | `uv run pytest -m lean -v tests/test_lean_export_compile.py` |
| **The Big Match (1968)** | Blackwell & Ferguson, *Ann. Math. Stat.* 39(1), pp. 159–163, 1968 | [big_match_1968.json](../examples/worked_examples/big_match_1968.json) · [BIG_MATCH_1968.md](worked_examples/BIG_MATCH_1968.md) | **Exact Python `Fraction`** *(stationary failure, discounted optimum `p*_λ = λ/(1+λ)`, exact DP for Blackwell–Ferguson counting strategy `BF(N)`)* | `uv run python scripts/worked_examples/big_match_analysis.py` |
| **Solan–Vieille (2002) Convergence Thresholds `T₀(ε)` & `λ₀(ε)`** | Solan & Vieille, *IJGT* 31(3), pp. 365–381, Vol. 31 2002/2003, Fig. 2, p. 370 | [SV02_CONVERGENCE_THRESHOLDS.md](worked_examples/SV02_CONVERGENCE_THRESHOLDS.md) · [solan_vieille_period2_rational_approx.json](../examples/profiles/solan_vieille_period2_rational_approx.json) | **Exact Python `Fraction`** *(`C_cycle = 82688/6475`, `C_stage_2B = 68800/6475`, `C_stage_g0 = 34400/6475` at `(1/4, 1/4)`, `B = 1`)* | `uv run python scripts/worked_examples/sv02_thresholds.py` |
| **Phase 1 Canary Spec (`SolanVieille2002.lean`)** | Solan & Vieille (2002), Fig. 2; `matheconlib#856` / `#254` prep | [PHASE1_SOLAN_VIEILLE_SPEC.md](matheconlib_prep/PHASE1_SOLAN_VIEILLE_SPEC.md) | **Design sketch** *(uncompiled Lean skeleton; raw `B = 4` vs. `1/4`-rescaled `[-1, 1]` API comparison)* | *Documentation / design spec (not compiled)* |
| **Phase 3 MDP Reduction & UE Bridge Sketch** | Solan & Vieille (2002), Fig. 2; `matheconlib#856` Phase 3/5 prep | [PHASE3_MDP_REDUCTION_SKETCH.md](matheconlib_prep/PHASE3_MDP_REDUCTION_SKETCH.md) | **Design sketch** *(uncompiled Lean skeleton for 2-state Bellman contraction `ρ_dev = 27/64`, `Anchor`, and Abel link)* | *Documentation / design spec (not compiled)* |

## Quick Reproduce Commands

```bash
# 1. Exact Big Match (1968) analysis: stationary failure, discounted value 1/2, and BF(N) DP
uv run python scripts/worked_examples/big_match_analysis.py

# 2. Exact Solan-Vieille (2002) T_0(epsilon) and lambda_0(epsilon) tables (B = 1 and B = 4)
uv run python scripts/worked_examples/sv02_thresholds.py

# 3. Compile freshly exported Lean 4 certificates and audit #print axioms
uv run pytest -m lean -v tests/test_lean_export_compile.py

# 4. Regenerate the gitignored Solan-Vieille handoff bundle (dist/solan_vieille_bundle/)
uv run python scripts/build_solan_vieille_bundle.py
```

## Key Verified Constants (Solan–Vieille 2002, `(1/4, 1/4)` Witness)

- **Period-2 unilateral max regret:** `128/6475` raw ($B = 4$, payoffs in `{-1, 0, 1, 4}`) and `32/6475` rescaled ($B = 1$, payoffs in `[-1, 1]`).
- **Tail-bound constants ($B = 1$, 0-indexed stages):**
  - Canonical 2-stage cycle bound: `C_cycle = 82688/6475` ($\approx 12.7703$)
  - Exact per-stage geometric bound ($2B$): `C_stage_2B = 68800/6475 = 2752/259` ($\approx 10.6255$)
  - Zero-continuation per-stage bound ($g = 0$): `C_stage_g0 = 34400/6475 = 1376/259` ($\approx 5.3127$)
- **Exact algebraic period-2 equilibrium root:** Unique real root of $27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0$ isolated via Sturm sequence and 40-step exact rational bisection in $(26547470883022/10^{14}, 26547470883024/10^{14})$ (width $< 10^{-24}$).

## Scope Reminder

Exact Python `Fraction`/Sturm results and exported Lean 4 arithmetic certificates apply strictly to the stated finite-period or finite-horizon classes. Game semantics and arbitrary history-dependent deviations are not yet formalized in Lean (see [PHASE3_MDP_REDUCTION_SKETCH.md](matheconlib_prep/PHASE3_MDP_REDUCTION_SKETCH.md)).
