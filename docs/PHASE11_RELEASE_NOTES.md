# UNIFORM `v2.0.0-rc3` Release Notes (Phase 11)

Phase 11 **closes Track A** — the general arbitrary-graph **Mertens–Neyman (1981)**
uniform value theorem (`MertensNeyman1981Stmt`) for all finite two-player zero-sum
stochastic games in Lean `4.36.0` — and delivers the **Track B** general-graph
multiplayer correlated-equilibrium infrastructure for **Solan–Vieille (2002)**,
including general `n`-player correlated minmax, communicating-component / finite-exit /
acyclic-DAG reductions, grim-trigger equilibrium & folk theorems, private-signal
autonomous correlation devices, and a kernel-verified strict separation (`1/2 < 3/4`)
between public and private correlated minmax punishment.

All new and existing Lean 4.36.0 proofs pass with **zero `sorry`**, **zero forbidden
tokens**, **zero custom axioms**, **zero statement-lock drift** (37 theorems, 19
definitions match baseline `ccd3099`), and `#print axioms ⊆ {propext, Classical.choice,
Quot.sound}` across **131** audited modules (**6,093** kernel theorems: 3,997 public,
2,096 private; **2,713** definitions).

---

## Highlights & Closed Milestones

### 1. Track A CLOSED — General Arbitrary-Graph Mertens–Neyman (1981) Theorem (`MertensNeyman1981Stmt`)
- **[`lean/Uniform/Phase11/MatrixMinmax.lean`](../lean/Uniform/Phase11/MatrixMinmax.lean):**
  - Proves von Neumann's Minimax Theorem (`exists_saddlePoint`) via Hahn–Banach
    separation on finite mixed-strategy simplices, matrix value uniqueness & Lipschitz
    bounds, Shapley's discounted operator `shapleyOp` (`(1 - λ)`-contraction), and
    existence/uniqueness of the discounted value vector `vLam`
    (`exists_unique_shapleyFixedPoint`).
- **[`lean/Uniform/Phase11/SemialgCurve.lean`](../lean/Uniform/Phase11/SemialgCurve.lean):**
  - Formalizes semialgebraic sets and cylindrical algebraic / Puiseux-style fractional
    variation bounds near `λ = 0⁺` (`semialg_curve_holder_deriv`), proves the graph of
    `λ ↦ vLam G λ` is semialgebraic (`isSemialg_vLamReal_graph`), and establishes
    existence of the uniform limit `v₀ = lim_{λ → 0⁺} v_λ` together with bounded
    total-variation / fractional-power error estimates (`exists_vLam_limit_and_variation`).
- **[`lean/Uniform/Phase11/MertensNeymanProof.lean`](../lean/Uniform/Phase11/MertensNeymanProof.lean):**
  - Constructs the discounted optimal stationary strategy family `σ_λ` and the
    Mertens–Neyman adaptive-discounting rule driven by cumulative empirical payoff
    shortfall against `v₀`, proves the supermartingale/Cesàro averaging concentration
    inequality uniformly over all opponent replies, and closes the universal arbitrary-graph
    theorem:
    - `Uniform.Phase11.MertensNeymanProof.mertensNeyman1981 : MertensNeyman1981Stmt`
    - `Uniform.Phase11.MertensNeymanProof.existsUnique_uniformValue_zeroSum`
    - `Uniform.Phase11.MertensNeymanProof.exists_uniformEquilibrium_zeroSum`

### 2. Track B — General-Graph Multiplayer Correlated Minmax, Component Reductions, Grim-Trigger CE & Private Autonomous Devices
- **[`lean/Uniform/Phase11/CorrelatedMinmax.lean`](../lean/Uniform/Phase11/CorrelatedMinmax.lean):**
  - Applies `mertensNeyman1981` to prove universal uniform correlated equilibrium for all
    finite two-player zero-sum stochastic games
    (`exists_uniformCorrelatedEquilibrium_zeroSum`), universal uniform Nash and
    correlated equilibrium for all finite one-player MDPs on arbitrary state graphs
    (`exists_uniformEquilibrium_onePlayer`,
    `exists_uniformCorrelatedEquilibrium_onePlayer`), and existence & uniqueness of the
    `n`-player correlated minmax vector `vMinmax : S → I → ℝ` via `coalitionGame G i`
    (`existsUnique_correlatedMinmax`).
- **[`lean/Uniform/Phase11/CommunicatingComponents.lean`](../lean/Uniform/Phase11/CommunicatingComponents.lean):**
  - Formalizes finite-graph reachability (`CanStep`, `CanReach`, `Communicates`),
    closed sets (`IsClosedSet`), minimal closed communicating components
    (`exists_minimalClosedSet`, `minimalClosedSet_communicates`), game restriction
    (`restrictGame`), disjoint closed-component gluing
    (`exists_uniformEquilibrium_of_closed_compl`,
    `exists_uniformCorrelatedEquilibrium_of_closed_compl`), finite-exit reduction to
    absorbing games reusing `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite`
    (`collapseToAbsorbing`, `exists_uniformEquilibrium_of_closed_insert`,
    `exists_uniformCorrelatedEquilibrium_of_closed_insert`), and arbitrary-depth
    acyclic/DAG hierarchies over any solved closed core (`HasAcyclicExitOver`,
    `exists_uniformEquilibrium_of_acyclicExit`,
    `exists_uniformCorrelatedEquilibrium_of_acyclicExit`).
- **[`lean/Uniform/Phase11/GrimTriggerCE.lean`](../lean/Uniform/Phase11/GrimTriggerCE.lean):**
  - Constructs pure behavioral plans with chronological first-deviator detection
    (explicit lag = 1 stage: `singleDeviator`, `firstDeviator`, `punishSuffix`,
    `grimTriggerProfile`), proves uniform Cesàro and normalized `λ`-discounted delivery
    and `ε`-IC (`grimTrigger_isUniformEquilibriumPayoff`,
    `grimTrigger_isUniformCorrelatedEquilibriumPayoff`,
    `grimTrigger_convex_isUniformCorrelatedEquilibriumPayoff`), and proves the universal
    two-player Mertens–Neyman punishment & folk theorem
    (`canUniformlyPunish_twoPlayer_minmax`,
    `exists_uniformCorrelatedEquilibrium_twoPlayer_of_irPurePlan`).
- **[`lean/Uniform/Phase11/AutonomousDevice.lean`](../lean/Uniform/Phase11/AutonomousDevice.lean):**
  - Formalizes true private-signal correlation devices (`PrivateCorrelationDevice A`,
    where player `i`'s deviation `δ : D.M i → Strategy A i` sees only private signal
    `m i`), preserving the `1 / λ` discount-scaling guard
    (`unnormalizedDiscounted_privateStream`), Abel/Cesàro transfer
    (`privateCorrelatedDelivers_average_to_discounted`), and Phase 10 public-device
    embedding (`isUniformPrivateCorrelatedEquilibriumPayoff_of_public`).
  - Proves the universal `n`-player stage-autonomous correlated grim-trigger folk theorem
    on arbitrary state graphs (`stageAutonomous_nPlayer_grimTrigger_folk`), pairing pure
    plans with jointly correlated `coalitionGame` punishment from `CorrelatedMinmax`.
  - Proves the **kernel-verified strict separation (`1/2 < 3/4`)** on the 3-player
    1-state game `threePlayerMinmaxGapGame`:
    - `threePlayerMinmaxGapGame_correlatedCoalition_holds_half` (`= 1/2` at all stages,
      horizons, and discount factors) & `threePlayerMinmaxGapGame_privateDevice_stage0_half`,
    - `threePlayerMinmaxGapGame_public_allows_three_quarters` (`≥ 3/4` under **every**
      Phase 10 public `CorrelationDevice D`),
    - `public_vs_private_correlated_minmax_strict_gap`.

---

## Honest Open Frontiers (Zero `sorry` in Tree)

| Frontier | Closed in `v2.0.0-rc3` (Phase 11) | Remaining `OPEN` Subgoal |
| :---: | :--- | :--- |
| **P4 — Track A (`MertensNeyman1981Stmt`)** | **CLOSED:** Universal arbitrary-graph finite two-player zero-sum uniform value (`Uniform.Phase11.MertensNeymanProof.mertensNeyman1981`) | None (Track A closed) |
| **P4 — Track B (`SolanVieille2002CorrelatedEqStmt`)** | **STRONG GENERAL-GRAPH REDUCTIONS + PRIVATE AUTONOMOUS MODEL CLOSED:** Universal 2-player zero-sum & 1-player MDP existence, universal `n`-player correlated minmax (`CorrelatedMinmax`), communicating-component / finite-exit / DAG reductions (`CommunicatingComponents`), 1-lag grim-trigger CE & 2-player folk theorem (`GrimTriggerCE`), universal `n`-player stage-autonomous correlated grim-trigger folk theorem & strict `1/2 < 3/4` public-vs-private minmax separation (`AutonomousDevice`) | General `n ≥ 3`-player non-absorbing existence under Phase 10's locked public `CorrelationDevice` (`SolanVieille2002CorrelatedEqStmt`): as proven by `public_vs_private_correlated_minmax_strict_gap`, public pre-play devices cannot enforce correlated minmax punishment (`1/2 < 3/4`), making general `n ≥ 3` public-device existence equivalent to the open problem of multiplayer public-correlated/Nash uniform equilibrium; full Solan–Vieille (2002) private-signal autonomous device existence on arbitrary `n ≥ 3` irreducible components remains a Phase 12 frontier |

---

## Verification & Release Scorecard Summary

- **Lean 4.36.0 build:** `lake build Uniform UniformTest` exit 0 (**6,621** jobs, 0 warnings).
- **Statement-hash lock:** `scripts/check_statement_lock.py` **PASS** (37 theorems, 19 definitions match `ccd3099`).
- **Axiom & token gate:** `scripts/check_lean_axioms.py --json` **PASS** (`131` modules audited, `6,093` theorems: `3,997` public, `2,096` private, `2,713` definitions, `{propext, Classical.choice, Quot.sound}` only, `0` custom axioms, `0` forbidden tokens).
- **Python tests & benchmarks:** `pytest tools/tests/test_fuzz_cert.py -v` (`7 passed`), `pytest -q` (`186 passed, 7 skipped`), `scripts/run_benchmarks.py --generate --markdown` (`11/11 passed`), `scripts/build_cert_bundle.py --check` exit 0 (`13` entries in [`SHA256SUMS`](../SHA256SUMS)).
