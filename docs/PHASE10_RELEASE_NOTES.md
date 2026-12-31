# UNIFORM `v2.0.0-rc2` Release Notes (Phase 10)

Phase 10 closes the **P5** (general-degree Sturm multiplicity soundness & in-kernel
`ℚ[z]/(p(z))` Solan–Vieille zero-regret bridge) and **P2** (pathwise subgame expectation
`E[liminf avg_n]` / `E[limsup avg_n]` upgrade of `CardozoQuittingSPE2026.at_most_four`)
frontiers in Lean `4.36.0`, and formalizes the **P4** statement, architecture, `1/λ`
discount-scaling and `StochasticBellman.Model` / `sigmaFiberEquiv` guards, and proved
subclasses for Mertens–Neyman (1981) zero-sum uniform value and Solan–Vieille (2002)
multiplayer uniform correlated equilibrium.

All new and existing Lean 4.36.0 proofs pass with **zero `sorry`**, **zero forbidden
tokens**, **zero custom axioms**, and `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`
across **124** audited modules (**5,696** kernel theorems: 3,715 public, 1,981 private;
**2,517** definitions).

---

## Highlights & Closed Subgoals

### 1. P5 CLOSED — General-Degree Sturm Multiplicity Soundness & `ℚ[z]/(p(z))` Bridge
- **[`lean/Uniform/Cert/SturmSoundness.lean`](../lean/Uniform/Cert/SturmSoundness.lean):**
  - Proves `realSignVariations_drop_eq_card_roots` for arbitrary squarefree degree-$d$ real
    Sturm chains `IsRealSturmSeq p L` (sign-perturbation invariance across non-root crossings,
    algebraic $(X - C\,r)$ factoring for exact drop of $1$ across simple roots,
    `isPreconnected_Icc` zero-root invariance, and `Finset.min'` induction on root count).
  - Bridges computable `Uniform.Phase8.SturmCert` list operations (`trimPoly`, `polyDeriv`,
    `polyRem`, `isSquareFree`, `sturmChain`, `signVariations`) directly to Mathlib
    `Polynomial ℚ` / `Polynomial ℝ`, closing `sturmVariationDrop_eq_card_roots` and
    general-degree `SturmCert.unique_real_root (c : SturmCert)`.
- **[`lean/Uniform/Cert/QuotientField.lean`](../lean/Uniform/Cert/QuotientField.lean):**
  - Builds a fully computable, zero-float, kernel-checked (`decide +kernel`) `ℚ[z]/(p(z))`
    quotient arithmetic wrapper (`qMod`, `qAdd`, `qSub`, `qNeg`, `qMul`, `qListSum`,
    `qListProd`) and exact rational Horner interval arithmetic (`polyIntervalBounds` +
    `polyIntervalBounds_sound`), with real evaluation homomorphisms `evalAt` at any real root.
  - Connects the Sturm-certified unique root `svRoot ∈ (53/200, 107/400) ⊂ (1/4, 27/100)` of
    $27z^4 - 121z^3 + 179z^2 - 96z + 15 = 0$ to exact zero-regret `Game.Delivers` and
    `IsUniformEquilibriumPayoff` on both `solanVieille2002` and `solanVieille2002Scaled`
    (`svExact_delivers_average`, `svExact_isUniformEquilibriumPayoff`,
    `svExactScaled_isUniformEquilibriumPayoff`).

### 2. P2 CLOSED — Pathwise Subgame Expectation Upgrade (`E[liminf_n avg_n]`, `E[limsup_n avg_n]`)
- **[`lean/Uniform/Phase10/PathwiseSubgameSPE.lean`](../lean/Uniform/Phase10/PathwiseSubgameSPE.lean):**
  - Defines subgame continuation plans `shiftBehavior`, `shiftPlan`, `shiftPlan_update`, and
    proves existence and uniqueness of subgame play-laws `unique_subgame_law`
    (`∀ σ h, ∃! μ, Law G.p (shiftPlan σ h) μ`).
  - Explicitly proves uniform boundedness, measurability (`playAverage_measurable_all`), and
    Bochner integrability (`playAverage_integrable_subgame`) of realized Cesàro averages under
    `Law G.p (shiftPlan σ h) μ`.
  - Proves Bochner Fatou (`integral_liminf_playAverage_le_liminf_integral`) and reverse-Fatou
    (`limsup_integral_le_integral_limsup_playAverage`) for uniformly bounded measurable payoff
    sequences, plus almost-sure convergence of realized Cesàro averages on all finite quitting
    games under any subgame law (`quitting_ae_liminf_eq_limsup`), collapsing expected and
    pathwise limits via `quitting_pathwise_eq_expected`.
  - Preserves all Phase 9 theorem signatures in `Uniform.Phase9.PathwiseSPEHelpers` untouched
    while adding the pathwise subgame upgrades `pathwise_subgame_liminf_limsup_of_subgameDelivers`,
    `pathwise_subgame_liminf_limsup_of_isUndiscountedSPE`, and
    `at_most_four_pathwise_subgame_liminf_limsup` (wiring `CardozoQuittingSPE2026.at_most_four`).

### 3. P4 ARCHITECTURE & PROVED SUBCLASSES — Mertens–Neyman (1981) & Solan–Vieille (2002)
- **[`lean/Uniform/Phase10/MertensNeyman1981.lean`](../lean/Uniform/Phase10/MertensNeyman1981.lean):**
  - Formalizes `IsZeroSum`, conservation laws (`stage_zeroSum`, `stream_zeroSum`,
    `average_zeroSum`, `discounted_zeroSum`, `unnormalizedDiscounted_zeroSum`),
    `HasUniformValue`, `MertensNeyman1981Stmt`, exact equivalence
    `hasUniformValue_iff_isUniformEquilibriumPayoff`, uniqueness `hasUniformValue_unique`,
    Abel/Cesàro transfer `hasUniformValue_of_average`, and positive scaling invariance
    `hasUniformValue_scale`.
  - Preserves the explicit `1/λ` discount scaling guard (`minmaxGame_Tgamma_eq_lambda_normalized`,
    `inv_lambda_mul_minmaxGame_Tgamma`) and thin `Equiv` action-menu adapter
    (`onePlayerMDP_bellman_inv_lambda_equiv` via `Game.onePlayerMDPMenuEquiv` /
    `StochasticBellman.sigmaFiberEquiv`).
  - Proves two complete subclasses with zero `sorry`:
    - **All finite 2-player zero-sum absorbing games** (`exists_uniformValue_of_isAbsorbingGame`,
      via `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite`).
    - **Non-absorbing cyclic 2-state benchmark (`p4TwoStateGame`)** matching
      `benchmarks/certs/p4_two_state_non_absorbing_discounted.cert.json` and
      `benchmarks/certs/p4_two_state_non_absorbing_mn.cert.json`: proves strict non-absorption
      (`p4TwoStateGame_non_absorbing`), exact `λ`-discounted zero-regret equilibrium
      (`p4TwoStateGame_discounted_delivers_zero`), exact `1/λ` unnormalized scaling invariance
      (`p4TwoStateGame_unnormalized_exact`), `StochasticBellman.bellman` fixed point
      (`p4TwoStateGame_onePlayerMDP_bellman`), and full Mertens–Neyman uniform value `0`
      (`p4TwoStateGame_hasUniformValue`).
- **[`lean/Uniform/Phase10/SolanVieille2002CE.lean`](../lean/Uniform/Phase10/SolanVieille2002CE.lean):**
  - Formalizes finite autonomous `CorrelationDevice A`, `CorrelatedDelivers`,
    `IsUniformCorrelatedEquilibriumPayoff`, `SolanVieille2002CorrelatedEqStmt`, Abel/Cesàro
    transfer (`correlatedDelivers_average_to_discounted`, `hasUniformCorrelatedPayoffs_iff_joint`),
    finite convex-hull closure (`CorrelationDevice.mixture`,
    `isUniformCorrelatedEquilibriumPayoff_convex`), positive scaling invariance, and the `1/λ`
    guard (`unnormalizedDiscounted_correlatedStream`).
  - Reuses P5's zero-regret `Game.Delivers` bridge directly
    (`solanVieille2002_correlatedDelivers_exact`,
    `solanVieille2002_isUniformCorrelatedEquilibriumPayoff_exact`,
    `solanVieille2002Scaled_isUniformCorrelatedEquilibriumPayoff_exact`) and proves existence for
    all finite absorbing/quitting games (`exists_uniformCorrelatedEquilibrium_of_isAbsorbingGame`,
    `exists_uniformCorrelatedEquilibrium_quitting_finite`) and the non-absorbing cyclic P4
    benchmark (`p4TwoStateGame_isUniformCorrelatedEquilibriumPayoff`).

---

## Honest Open Frontiers (Zero `sorry` in Tree)

| Frontier | Closed in `v2.0.0-rc2` (Phase 10) | Remaining `OPEN` Subgoal |
| :---: | :--- | :--- |
| **P2** | **CLOSED:** Pathwise subgame expectation bounds `E[liminf avg_n]` / `E[limsup avg_n]` under `Law p (shiftPlan σ h) μ` for all histories `h`, instantiating `CardozoQuittingSPE2026.at_most_four` (`Uniform.Phase10.PathwiseSubgameSPE`) | None (P2 closed) |
| **P5** | **CLOSED:** General-degree squarefree Sturm root-counting soundness (`Uniform.Cert.SturmSoundness`) and in-kernel `ℚ[z]/(p(z))` zero-regret Solan–Vieille `Game.Delivers` / `IsUniformEquilibriumPayoff` bridge (`Uniform.Cert.QuotientField`) | Optional concrete Lean regret receipt for the 3-player normal-form golden-ratio example (`p5_sturm_3p_irrational`; Sturm root already Lean-verified) |
| **P4** | **PARTIAL (Architecture + Subclasses CLOSED):** `MertensNeyman1981Stmt` & `SolanVieille2002CorrelatedEqStmt`, equivalence/uniqueness/convexity/Abel/`1/λ`/`sigmaFiberEquiv` bridges, all finite absorbing/quitting games, and the non-absorbing cyclic 2-state benchmark (`p4TwoStateGame`) | General arbitrary-graph multi-state non-absorbing existence proofs: full Puiseux-series / Big-Match adaptive discounting for `MertensNeyman1981Stmt`, and recursive communication-device construction for `SolanVieille2002CorrelatedEqStmt` |

---

## Certificate Bundle & Release Scorecard Summary

- Certificates in `certificates/`: **7** total (**6** `LEAN_VERIFIED`, **1** `ORACLE_VERIFIED`, 0 `PROPOSED`) — `p5_sturm_solan_vieille_exact.cert.json` upgraded to `LEAN_VERIFIED`.
- Benchmarks in `benchmarks/manifest.json`: **11/11** passed (**9** `LEAN_VERIFIED`, **2** `PROPOSED` with `ORACLE_VERIFIED` exact checks: `three_player_absorbing_proposed` and `p5_sturm_3p_irrational`).
- Checksums refreshed in [`SHA256SUMS`](../SHA256SUMS) (13 entries) and [`docs/RELEASE_SCORECARD.json`](RELEASE_SCORECARD.json).
