# Phase 11 proof boundaries

The three `certificates/phase11_*.receipt.json` files identify Lean propositions.
The axiom audit checks the theorem names against the compiled library. The bundle
checks inventory membership and hashes the files. These receipts do not contain
solver inputs and are counted separately from the seven oracle certificates.

* **Gap** uses the private device at stage zero. The all-stage half payoff is for
  the coalition strategy. A public response can attain at least three quarters.
* **DAG** has a strict edge from true to false, with false absorbing. Its
  equilibrium follows from rank descent outside self-loops, with empty core.
* **Cycle** alternates states under every action. Mertens–Neyman gives a unique
  uniform value. The receipt makes no numerical value claim.

## Remaining bridge lemmas

* **#5**. `rankedZeroCore` allows arbitrary dynamics in a zero-reward closed
  core. For general positive recursive games, replace the single-state
  insertion step by a theorem for a communicating block with exits into a
  solved closed set. Construct one profile per tolerance controlling deviations
  before exit and preserving the continuation guarantee at every exit history.
* **#2**. `reachableBottom` is graph reachability, with no probability-one
  hitting assertion. `rankedZeroSumCore` solves general-sum predecessors of a
  zero-sum core for players indexed by Fin 2. An arbitrary two-player block
  needs feasible continuation payoffs above both punishment levels and a
  strategy maintaining those bounds after every unilateral deviation,
  including deviations that keep the play inside the block indefinitely.
* **#1**. For each tolerance construct a finite device and a common horizon
  threshold. For all later horizons, states and players, show target accuracy
  and bound each signal's unnormalized gain as in `signalRegret` with budgets
  summing to at most the tolerance. This requires statistical tests controlling
  false alarms and missed deviations on recurrent components. Then
  `privateUniformOfAverage` supplies both evaluation families. Keep the
  existing inverse-discount normalization and `sigmaFiberEquiv` adapter.

## Phase 12 results and open targets

The ramification target in #4 is proved. The other displayed targets are open
propositions in the usual finite game context with nonempty actions.

### #4 · Ramification

[Series.lean](../lean/Uniform/Phase12/Series.lean) (`a230cbd`, extended in `c0e1589` and `afacb0e`, verified 2027-01-01) proves:
- `rootSeries`: absolute convergence for `|aₙ| ≤ C Rⁿ` and `R |t| < 1` with `0 ≤ R`.
- `analyticAt_tsum_of_geom_bound` & `ramifiedBranch_analyticAt_of_geom_bound`: lifts any geometrically bounded ramified power series directly to `AnalyticAt ℝ f 0` satisfying `t ^ q < d ∧ v (t ^ q) = f t` on `(0, r)`.
- `analyticAt_evalBiv`, `hasFDerivAt_evalBiv`, `analyticBranch_of_simple_root`, and `analyticRamifiedBranch_of_simple_root`: full Real-Analytic Implicit Function Theorem for bivariate polynomials `P ∈ ℝ[λ][Y]` via Mathlib's `OpenPartialHomeomorph.hasFPowerSeriesAt_symm`, proving that any curve `v` satisfying `P(t, v(t^q)) = 0` with `P(0, y₀) = 0` and simple root `∂_Y P(0, y₀) ≠ 0` is identically equal to a real-analytic function `f` at `0` on `(0, r)`.
- **Singular Newton–Puiseux blow-up (`c0e1589`)**:
  - `bivSupport`, `newtonWeight`, `newtonEdgePoly`, and `exists_newton_lower_edge_slope`: extracts coprime positive slope `(p, q)` and minimal `y`-order `j₀` for any bivariate polynomial `P ∈ ℝ[λ][Y]` with `P(0, 0) = 0`, `P(x, 0) ≠ 0`, and `P(0, Y) ≠ 0`, proving `p * j₀ ≤ q * i + p * j` globally and `natDegree (newtonEdgePoly P p q (p * j₀)) = j₀` with at least two nonzero terms.
  - `strictTransform`, `evalBiv_strictTransform`, `strictTransform_map_evalZero`, `rootMultiplicity_strictTransform_zero`, `multiplicity_drop_of_simple_root`, and `multiplicity_strict_drop_of_simple_root`: formalizes the exact blow-up $x = t^q$, $y = t^p(a + \tilde{y})$ with `evalBiv P (t^q) (t^p (a + u)) = t^N * evalBiv (strictTransform P p q N a) t u`, equates `(strictTransform P p q N a)(0, Y)` to `E(a + Y)`, and proves strict multiplicity drop to `1 < j₀` at any simple edge root `a`.
  - `analyticRamifiedBranch_of_newton_simple_root`: feeds the strict transform directly into `analyticRamifiedBranch_of_simple_root` to produce a convergent real-analytic Puiseux branch `f` at `0` satisfying `t ^ q < d ∧ v (t ^ q) = f t` on `(0, r)`.
- **Iterated Newton–Puiseux blow-up resolution (`afacb0e`)**:
  - `rootMultiplicity_strictTransform_le`, `multiplicity_nonincrease_of_edge_root`, `analyticRamifiedBranch_compose`, `BlowupResolution`, and `analyticRamifiedBranch_of_blowupResolution`: proves global multiplicity non-increase across arbitrary edge roots, composes ramified analytic branches along iterated monomial blow-ups `(q, p, a)`, and discharges any finite `BlowupResolution` tree to a convergent real-analytic Puiseux branch at `0`.

- `exists_newton_rescaled_limit` gives a finite edge root by bounding the quotient and using semialgebraic convergence. `exists_newton_rescaled_limit_ne_zero` proves nonvanishing when the edge meets the horizontal axis. An intermediate edge can have a zero root.
- `exists_analyticRamifiedBranch_of_bezout` uses lexicographic induction on the root multiplicity and the order of the nonzero Bézout polynomial `R`. When multiplicity `j₀ ≥ 2` persists, the binomial edge forces `q = 1` and the order of `R` drops by `p * j₀ - p > 0`.
- `semialg_branch_leading_term` gives eventual constancy or a finite nonzero limit of `(v(t^q) - c) / t^p` with `p, q > 0` and `c = lim v`. `vLamReal_joint_analyticRamified` gives one common ramification index and radius for all states of a finite two-player zero-sum game.

For a bounded branch `v` on `(0, d)` with semialgebraic graph and `d > 0`, `semialg_branch_analyticRamified` proves

```lean
∃ (q : ℕ) (r : ℝ) (f : ℝ → ℝ), 0 < q ∧ 0 < r ∧ AnalyticAt ℝ f 0 ∧
  ∀ t ∈ Set.Ioo 0 r, t ^ q < d ∧ v (t ^ q) = f t
```

### #5 · Three-player block insertion

[Block.lean](../lean/Uniform/Phase12/Block.lean) (`09790c6`, lint-cleaned in `22745b8`, extended in `6de4e54`, verified 2027-01-02) proves:
- `blockDecay`, `blockDecay_sum_le`, `blockDecay_average_le`, and `blockDecay_discounted_le`: geometric stage-reward decay `|G.stage σ i n h s| ≤ w s * r^n` lifted to cumulative `w s / (1 - r)`, Cesàro `O(1 / n)`, and discounted `l * w s / (1 - (1 - l) * r)` bounds for `0 ≤ r < 1`.
- `collapseClosedSet`, `sum_stage_splice_dev_le_closed`, `abs_sum_stage_splice_sub_le_closed`, `uniformEquilibrium_of_collapsedClosedSet`, and `exists_uniformEquilibrium_extension_of_collapsedClosedSet`: generalizes single-state `collapseToAbsorbing` to arbitrary multi-state cyclic blocks `Cᶜ` above any solved closed set `C`, proving that any uniform equilibrium of `collapseClosedSet G C vC` extending `vC` splices cleanly with `σ_C` to yield `G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s`.
- `extendByConst`, `collapseClosedSet_equilibrium_of_exitDrift`, `threePlayer_positiveRecursive_blockInsertion_of_collapsed`, and `threePlayer_positiveRecursive_blockInsertion_of_exitDrift`: reduces 3-player positive recursive communicating-block insertion directly to Cesàro exit delivery + pure-deviation non-positive block-exit drift on `collapseClosedSet G C vC`.
- `exists_collapseClosedSet_nonneg_target` selects a nonnegative statewise Bellman limit extending `vC` and a stationary profile with pure-deviation continuation ceilings. `positiveRecursive_blockInsertion_of_uniform_exit` proves uniform equilibrium extension when every joint action outside `C` has a uniformly positive exit probability.
- **Zero-target non-exit & `k`-step on-path exit control (`6de4e54`)**:
  - `collapseClosedSet_equilibrium_of_zeroTarget`: proves `stationaryProfile xstar` is an exact zero-regret uniform equilibrium whenever the Bellman limit satisfies `v s i = 0` outside `C`, even under 100% strategic non-exit.
  - `kStepStayProb`, `kStepStayProb_nonneg`, `kStepStayProb_le_one`, `kStepStayProb_add_le`, `kStepStayProb_le_pow_div`, `collapseClosedSet_equilibrium_of_kStepExit`, and `positiveRecursive_blockInsertion_of_zeroTarget_or_kStepExit`: generalizes 1-step uniform exit of all actions to `k`-step on-path exit (or zero-target non-exit) with **no exit assumption on unilateral deviations** (deviators can stay inside `Cᶜ` indefinitely and are controlled unconditionally by pure-deviation superharmonicity and nonnegativity `0 ≤ v`).

**Remaining post-GA boundary (`#5`)**: Unrestricted 3-player positive recursive block insertion still requires Solan (1999) / Flesch–Thuijsman–Vrieze (1997) perturbed/periodic exit constructions when the vanishing-discount stationary limit `xstar` has a closed recurrent subset inside `{s ∉ C | ∃ i, v s i > 0}` with strictly positive target value and zero on-path exit. For zero rewards outside `C` and nonnegative continuation `vC`, the full open target remains:

```lean
∀ (hC : IsClosedSet G C) (vC : ↥C → Fin 3 → ℝ),
  (∀ s ∉ C, ∀ t ∉ C, Communicates G s t) →
  (∀ s ∉ C, ∀ i a, (G.stageGame s).payoff i a = 0) →
  (∀ s i, 0 ≤ vC s i) →
  (restrictGame G C hC).IsUniformEquilibriumPayoff vC →
  ∃ v, G.IsUniformEquilibriumPayoff v ∧ ∀ s : ↥C, v s.val = vC s
```

### #2 · Two-player punishment

[Punishment.lean](../lean/Uniform/Phase12/Punishment.lean) (`e650c5e`, extended in `24f6613`, `f2a7785`, `ef7a06b`, verified 2027-01-02) proves:
- `punishment` & `superharmonic_of_pure_responses` & `punishment_of_pure`: reduces mixed-response superharmonic ceilings to pure-action response inequalities `b : A s i` and lifts them to every future stage under arbitrary behavioral deviations `τ` (including non-exiting deviations on cyclic graphs).
- `punishment_average` & `punishment_discounted`: lifts pure-action superharmonic punishment directly to finite-horizon Cesàro averages (`n ≥ 1`) and normalized `l`-discounted payoffs (`0 < l < 1`).
- `harmonic_stage`, `equilibrium_of_superharmonic_delivery`, `equilibrium_of_harmonic_superharmonic`, and `twoPlayer_equilibrium_of_pure_superharmonic`: proves `G.IsUniformEquilibriumPayoff v` (both Cesàro and discounted) from behavioral Cesàro delivery plus pure-action superharmonic ceilings on arbitrary finite cyclic state graphs.
- **Vieille communicating-block & exit-payoff reduction (`24f6613`)**:
  - `IsCommunicatingBlock`, `isCommunicatingBlock_of_minimalClosedSet`, `stationaryProfile`, `blockStayProb`, `blockExitProb`, `blockExitPayoff`, `blockExitDist`, and `blockExitDrift`: formalizes finite communicating classes, normalized block-exit distributions on `S \ B`, and the exact stay/exit drift identity `expect_transition_eq_add_blockExitDrift` (`E_{q(s,a)}[v] = c + blockExitDrift G B v c s a`) for block-constant payoffs `v|_B = c`.
  - `subharmonic_stage` & `subharmonic_average`: lifts non-negative on-path exit-payoff drift to finite-horizon Cesàro lower bounds.
  - `twoPlayer_equilibrium_of_communicatingBlock_exitDrift` & `twoPlayer_equilibrium_of_stationary_communicatingBlock`: proves that any behavioral or nearly-stationary communicating-block profile with non-negative on-path exit-payoff drift and non-positive pure-deviation exit-payoff drift induces the Cesàro delivery and pure-response superharmonic hypotheses of `twoPlayer_equilibrium_of_pure_superharmonic`, yielding `G.IsUniformEquilibriumPayoff v`.
- `exists_discountedStationaryEq` and `exists_vanishingDiscount_stationary` construct stationary equilibria and a sequence with discounts tending to zero. `vanishingDiscount_blockExit_selection` identifies conditional exit lotteries when the limiting payoff is constant on the block and the relevant exit probability is positive.
- `exists_twoPlayer_puiseux_minmax_punishment` identifies the analytic endpoints with the two uniform punishment levels, accounting for the sign of player 1's auxiliary game.
- **Discounted minmax IR, zero-exit conditional lottery extraction & bias-potential punishment (`f2a7785`, `ef7a06b`)**:
  - `discountedStationaryEq_ge_vLam_zero`, `discountedStationaryEq_ge_vLam_one`, and `exists_vanishingDiscount_ir_harmonic_limit`: proves every finite two-player game has a vanishing-discount limit `(v, xstar)` simultaneously harmonic on path, pure-deviation superharmonic, and individually rational (`u s i ≤ v s i`) above the Puiseux/Mertens–Neyman uniform minmax vector `u`.
  - `vanishingDiscount_zeroExit_exitLottery_limit`: extracts a subsequence, limiting discount-to-exit ratio `α ∈ [0, 1]`, and limiting conditional exit lottery `ν : FinDist S` supported on `S \ B` even when the limit profile `xstar` has zero exit probability from block `B`, proving the exact Vieille convex combination `v s i = α * E_{xstar}[r_i] + (1 - α) * E_ν[v]` on singleton zero-exit blocks `B = {s}`.
  - `punishment_sum_of_biasPotential`, `equilibrium_of_biasPotential_delivery`, and `twoPlayer_equilibrium_of_biasPotential`: proves telescoping relative-value bias-potential (`φ : S → ℝ`) superharmonic punishment `≤ n * (v + ε) + φ(s) + H`, removing the single-stage payoff cap `r ≤ v` on cyclic zero-exit blocks.

**Remaining post-GA boundary (`#2`)**: Unrestricted Vieille (2000) existence for arbitrary two-player games still requires Vieille's compensated-strategy construction, solvent/controllable set recursion, and statistical mixed-strategy deviation tests on multi-state zero-exit blocks. For `I = Fin 2` the full open target remains:

```lean
∃ v : S → Fin 2 → ℝ, G.IsUniformEquilibriumPayoff v
```

### #1 · Private monitoring

[Monitor.lean](../lean/Uniform/Phase12/Monitor.lean) (`94416b2`, extended in `72d0736` and `9011b7b`, verified 2027-01-02) proves:
- `monitorBudget` & `monitorBudgetWithMargin`: unnormalized fiber second-moment budget with tolerance margin `η` on the non-alarm event `z m ^ 2 < d ^ 2`.
- `productD_expect_coord`, `productD_expect_mul_coords`, `productEmpiricalMeanVariance`, and `productMeanMonitoringBudget`: exact `1 / K` variance decay for `K`-sample empirical mean tests over `FinDist.productD` and resulting monitoring budget `η + σ² B / (K d²)`.
- `fiberRegretOfScore`, `privateDevRegretOfScores`, and `privateUniformOfFiberScores`: connects per-signal second-moment scores with the game's intrinsic `2 * G.payoffBound` cap through `signalRegret` and `privateUniformOfAverage` directly to `IsUniformPrivateCorrelatedEquilibriumPayoff G v`.
- **Solan–Vieille `K`-block recurrent score construction (`72d0736`)**:
  - `blockEmpiricalScore`, `centeredBlockScore`, `blockScore_falseAlarm_prob_le`, `blockScore_missedDetection_prob_le`, `blockScore_falseAlarm_and_missedDetection_tradeoff`, and `exists_blockCount_for_budget`: formalizes `K`-block empirical scores over finite product laws, proves the simultaneous false-alarm (`≤ σ² / (K d²)`) vs. `Δ`-shifted missed-detection (`≤ σ'² / (K (Δ - d)²)`) trade-off via `productEmpiricalMeanVariance`, and calibrates `K` Archimedeanly.
  - `fiberBlockScore_secondMoment_le`, `privateDevRegretOfBlockScores`, `privateUniformOfBlockScores`, and `privateUniformDiscountedRegretOfBlockScores`: lifts `K`-block fiber scores through `Fintype.sum_fiberwise` (collapsing fiber masses to `1`, independent of `|D.M i|`) directly into `privateUniformOfFiberScores`, bounding private-deviation regret uniformly in both horizon `n ≥ N` and discount factor `0 < l ≤ l₀`.
- **Concrete autonomous `K`-block product device & exact fiber factorization (`9011b7b`)**:
  - `transposeBlockEquiv`, `blockMarginal`, `blockCondDist`, `blockCondDist_mul_marginal`, and `blockProductDevice`: constructs the concrete game-level autonomous `K`-block product `PrivateCorrelationDevice A` drawing `K` independent correlated block signal profiles `ω k ~ ρ k` and delivering `k ↦ ω k j` privately to each player `j`.
  - `blockProductDevice_law_pmf`, `blockProductDevice_fiber_mass`, `blockProductDevice_fiber_exact_factorization`, `blockProductDevice_devRegret_le`, and `privateUniformOfBlockProductDevice`: proves exact equality between the fiber pushforward law and `(fiber mass) * (FinDist.productD (fun k => blockCondDist (ρ k) i (x k))).pmf ω`, unconditionally discharging the abstract product-law dominance assumption of `privateUniformOfBlockScores` and proving `IsUniformPrivateCorrelatedEquilibriumPayoff G v` directly on `blockProductDevice`.

**Remaining post-GA boundary (`#1`)**: Unrestricted multiplayer private correlated equilibrium existence (Solan–Vieille 2002) still requires constructing the recursive multi-block communicating-component schedule and recurrent-component statistical deviation tests supplying the non-alarm regret hypothesis for arbitrary general-sum multiplayer games. The full open target remains:

```lean
∃ v : S → I → ℝ, ∀ ε : ℝ, 0 < ε →
  ∃ (D : PrivateCorrelationDevice A) (N : ℕ), 1 ≤ N ∧
    ∀ n ≥ N, PrivateCorrelatedDelivers G (fun x => average x n) v ε D
```

### Sprint Continuation Verification Log (2027-01-01 – 2027-01-02)

| Item | Track | Status | Commit | Summary |
| --- | --- | --- | --- | --- |
| `#31` | PyO3 / Maturin Bindings | Closed | `5402f35` | Feature-gated `extension-module`/`abi3-py311` in `uniform-rs/Cargo.toml` + `pyproject.toml`, replaced FFI `.unwrap()` with `PyResult`, added Rust unit tests and Python smoke/parity tests. |
| `#50` | External SMT Solver Deps | Closed | `7798623` | Added deterministic `Z3_BIN`/`CVC5_BIN`/`CARCARA_BIN`/`DRAT_TRIM_BIN`/`CADICAL_BIN` > `PATH` > local toolchain resolution, pre-flight diagnostics, and explicit failure gating without silent skips. |
| `#1` | Wave 3 Lean 4 (Private Monitoring) | Advanced (Bridge Closed) | `94416b2` | Proved `monitorBudgetWithMargin`, `FinDist.productD` `1/K` empirical-mean variance decay, fiber regret aggregation, and `privateUniformOfFiberScores` (`0 sorry`, standard axioms). |
| `#2` | Wave 3 Lean 4 (Two-Player Punishment) | Advanced (Bridge Closed) | `e650c5e` | Proved pure-response reduction, Cesàro & discounted punishment lifting, harmonic recursion, and `twoPlayer_equilibrium_of_pure_superharmonic` (`0 sorry`, standard axioms). |
| `#4` | Wave 3 Lean 4 (Analytic Ramification) | Advanced (Simple-Root IFT Closed) | `a230cbd` | Proved `analyticAt_tsum_of_geom_bound`, `ramifiedBranch_analyticAt_of_geom_bound`, `analyticBranch_of_simple_root`, and `analyticRamifiedBranch_of_simple_root` (`0 sorry`, standard axioms). |
| `#4` | Wave 3 Deep Core (Newton–Puiseux Blow-Up) | Advanced (Singular Blow-Up Closed) | `c0e1589` | Proved `exists_newton_lower_edge_slope`, `evalBiv_strictTransform`, `strictTransform_map_evalZero`, `rootMultiplicity_strictTransform_zero`, `multiplicity_drop_of_simple_root`, and `analyticRamifiedBranch_of_newton_simple_root` (`0 sorry`, `-DwarningAsError=true`, standard axioms). |
| `#2` | Wave 3 Deep Core (Communicating Blocks) | Advanced (Block-Exit Drift Closed) | `24f6613` | Proved `IsCommunicatingBlock`, `blockExitDist`, `blockExitDrift`, `expect_transition_eq_add_blockExitDrift`, `subharmonic_average`, `twoPlayer_equilibrium_of_communicatingBlock_exitDrift`, and `twoPlayer_equilibrium_of_stationary_communicatingBlock` (`0 sorry`, `-DwarningAsError=true`, standard axioms). |
| `#1` | Wave 3 Deep Core (Recurrent Block Score) | Advanced (`K`-Block Score Closed) | `72d0736` | Proved `blockScore_falseAlarm_and_missedDetection_tradeoff`, `exists_blockCount_for_budget`, `fiberBlockScore_secondMoment_le`, `privateDevRegretOfBlockScores`, `privateUniformOfBlockScores`, and `privateUniformDiscountedRegretOfBlockScores` (`0 sorry`, `-DwarningAsError=true`, standard axioms). |
| `CI` | Multi-Layer Release Gate | Closed | `b023c14` | Added `.github/workflows/uniform-release-gate.yml` (`lean-kernel-gate`, `rust-maturin-gate`, `python-smt-gate`, `trust-and-parity-gate`, `uniform-release-parity-gate`). |
| `#5` | Wave 4 Lean 4 (Block Insertion) | Advanced (Closed-Set Splicing Closed) | `09790c6` | Proved `blockDecay_*`, `collapseClosedSet`, `uniformEquilibrium_of_collapsedClosedSet`, `collapseClosedSet_equilibrium_of_exitDrift`, and `threePlayer_positiveRecursive_blockInsertion_of_exitDrift` in `Block.lean`. |
| `#10` | Wave 4 Lean 4 (Essential APS Core) | Advanced (Knaster–Tarski GFP Closed) | `87a5f0d` | Proved `essentialB_union`, `essentialB_iUnion`, `essentialB_largestSelfGenerating_eq`, `essentialB_halfspace_sound`, `essentialB_convex_same_successor`, and `promisePlan_of_selfGenerating` in `Essential.lean`. |
| `#7/#8/#9` | Wave 4 Lean 4 (Belief, Population, Clock) | Advanced (Phase 12 Cores Closed) | `16c9264` | Proved `expect_filterDist_eq_predict` & `filterChain` (`Belief.lean`), `meanField_nash_of_lipschitz` (`Population.lean`), and `isPoissonClockDiscountedEquilibriumPayoff_iff_discrete` (`Clock.lean`). |
| `#4` | Wave 4 Lean 4 (Iterated Blow-Up & Full Ramification) | Closed | `afacb0e`, `fa5358a` | Proved `BlowupResolution`, Bézout lexicographic descent, `semialg_branch_analyticRamified`, and `vLamReal_joint_analyticRamified` in `Series.lean`. |
| `QA` | Wave 4 Oracles, Lint & Blueprint CI | Closed | `038acd0`, `22745b8`, `a5821d9` | Added rational exactness property tests + period-3 oracle, eliminated all Wave 4 Lean lint/style warnings, fixed `docs-blueprint.yml` `lean/` project root, and upgraded `actions/cache` / Pages actions to Node 24. |
| `Bench-100` | First-Batch Promotion (`#12..#15`) | Closed | `bb88c2e` | Promoted `big_match_1968_discounted` (`LEAN_VERIFIED`), `three_player_positive_recursive_block`, `three_player_mesh_period3_worked`, and `two_player_cycle_mixed_exact` (`ORACLE_VERIFIED`) in `benchmarks/manifest.json` and `UNIFORM-Bench-100.json` (15/15 passing; 12 `LEAN_VERIFIED`, 3 `ORACLE_VERIFIED`, 85 `PROPOSED`). |
| `#2` | Final Frontier (IR, Zero-Exit Lottery, Bias-Potential) | Advanced (Post-GA Boundary Documented) | `f2a7785`, `ef7a06b` | Proved `discountedStationaryEq_ge_vLam_zero/one`, `exists_vanishingDiscount_ir_harmonic_limit`, `vanishingDiscount_zeroExit_exitLottery_limit`, and `twoPlayer_equilibrium_of_biasPotential` (`0 sorry`, 0 new lint). |
| `#5` | Final Frontier (Zero-Target & `k`-Step Exit) | Advanced (Post-GA Boundary Documented) | `6de4e54` | Proved `collapseClosedSet_equilibrium_of_zeroTarget`, `kStepStayProb_*`, `collapseClosedSet_equilibrium_of_kStepExit`, and `positiveRecursive_blockInsertion_of_zeroTarget_or_kStepExit` without deviation exit assumptions (`0 sorry`, 0 new lint). |
| `#1` | Final Frontier (Concrete `K`-Block Product Device) | Advanced (Post-GA Boundary Documented) | `9011b7b` | Constructed `blockProductDevice` and proved `blockProductDevice_fiber_exact_factorization` and `privateUniformOfBlockProductDevice` (`0 sorry`, 0 new lint). |
| `#7` | Final Frontier (Observation Strategies & History Law) | Closed | `ef9448b` | Constructed `ObsControl`, `BeliefControl`, `obsControlOfBelief`, `obsHistoryLaw`, and proved `obsHistoryLaw_pmf_eq_marginal_mul_posterior`, `expect_obsHistoryLaw_eq_expect_posterior`, and `expect_stagePayoff_of_beliefControl` (`0 sorry`, 0 new lint). |
| `#8` | Final Frontier (Multistate MFE Convergence) | Closed | `db8eea9` | Constructed `empiricalDist`, `l1Dist`, `mfStep`, `IsMultistateMFE`, and proved `empiricalDist_l1_update_le`, `mfIter_tendsto_mfe`, `finitePopulation_shadowing_l1_le`, `multistate_meanField_nash_of_mfe`, and `exists_multistate_population_mfe_convergence` (`0 sorry`, 0 new lint). |
| `#9` | Final Frontier (Measurable Poisson Path Laws) | Closed | `0d6501d` | Constructed `poissonJumpMeasure` (`IsProbabilityMeasure`), `poissonFlow`, `poissonTimeAvg`, and proved `poissonFlow_eq_integral`, `continuousTime_avg_integral_eq_poissonTimeAvg`, `abs_poissonTimeAvg_sub_le_of_cesaro`, and `isPoissonClockUniformEquilibriumPayoff_of_uniform` (`0 sorry`, 0 new lint). |
| `#10` | Final Frontier (V-Polytopes & Behavioral Promises) | Closed | `b6e4e6a` | Verified `clipGenerators` / `clipHalfspaces` soundness & completeness (`ratConvexHull_clipGenerators_eq`, `ratConvexHull_erase_of_mem`, `essentialB_component_eq_ratConvexHull_clip`), `exists_threat_quitProb_indifferent`, and behavioral uniform equilibrium realization (`essentialQuittingGame`, `promisePlanProfile_stream_eq`, `promisePlanProfile_incentive_compatible`, `essentialQuittingGame_isUniformEquilibriumPayoff`) (`0 sorry`, 0 new lint). |

Updated Lean kernel inventory across **149 audited modules** with **6,815 kernel theorems** (`4,429` public, `2,386` private), **2,990 definitions**, **0 custom axioms** and **0 forbidden tokens**.

### Further foundations

| Item | Status | Proved | Scope / Post-GA Notes |
| --- | --- | --- | --- |
| #7 | **Closed** | [Belief.lean](../lean/Uniform/Phase12/Belief.lean): `filterStep`, `predictDist`, `filterDist`, `filterDist_unique`, `obsMarginal`, `expect_filterDist_eq_predict`, `filterChain`, `ObsControl`, `BeliefControl`, `obsControlOfBelief`, `obsHistoryLaw`, `obsPathMarginal`, `obsHistoryLaw_pmf_eq_marginal_mul_posterior`, `expect_obsHistoryLaw_eq_expect_posterior`, `obsControlOfBelief_eq_apply_posterior`, and `expect_stagePayoff_of_beliefControl`. | Exact multi-step Bayesian filtering–history law factorization and belief-strategy sufficiency proved for arbitrary finite observation kernels and horizons. |
| #8 | **Closed** | [Population.lean](../lean/Uniform/Phase12/Population.lean): `empiricalInfluence`, `empiricalInfluence_bounded`, `empiricalInfluence_hamming`, `meanField_nash_of_lipschitz`, `empiricalDist`, `l1Dist`, `empiricalDist_l1_update_le`, `mfStep`, `IsMultistateMFE`, `mfIter_l1_le_pow`, `mfIter_tendsto_mfe`, `finitePopulation_shadowing_l1_le`, `multistate_meanField_nash_of_mfe`, and `exists_multistate_population_mfe_convergence`. | Proved under `L¹`-contracting multistate mean-field flow (`0 ≤ ρ < 1`), `L`-Lipschitz payoffs, and bounded one-step propagation-of-chaos error `δ`; non-contracting multi-equilibrium selection remains out of scope. |
| #9 | **Closed** | [Clock.lean](../lean/Uniform/Phase12/Clock.lean): `clockBellman`, `clockBellman_expect`, `poissonJumpPmf_tsum_one`, `poissonWeight_le_iff`, `isPoissonClockDiscountedEquilibriumPayoff_iff_discrete`, `poissonJumpMeasure` (`IsProbabilityMeasure`), `poissonFlow`, `poissonFlow_eq_integral`, `integral_poissonJumpPmf_eq_tail`, `poissonTimeAvg`, `continuousTime_avg_integral_eq_poissonTimeAvg`, `abs_poissonTimeAvg_sub_le_of_cesaro`, `poissonTimeAvg_le_of_cesaro_le`, `IsPoissonClockUniformEquilibriumPayoff`, and `isPoissonClockUniformEquilibriumPayoff_of_uniform`. | Exact continuous-time measurable Bochner-integral transfer proved simultaneously for all finite horizons `T ≥ T₀` and all discount rates `0 < β ≤ β₀`. |
| #10 | **Closed** | [Essential.lean](../lean/Uniform/Phase12/Essential.lean): `survivesIteration`, `essentialB_mono`, `essentialB_iter_antitone`, `essentialB_union`, `essentialB_iUnion`, `essentialB_largestSelfGenerating_eq`, `essentialB_halfspace_sound`, `essentialB_convex_same_successor`, `promisePlan_of_selfGenerating`, `ratConvexHull`, `ratConvexHull_erase_of_mem`, `clipGenerators`, `ratConvexHull_clipGenerators_eq`, `clipHalfspaces`, `ratConvexHull_clipHalfspaces_eq`, `essentialB_component_eq_ratConvexHull_clip`, `exists_threat_quitProb_indifferent`, `essentialQuittingGame`, `TerminatingPromisePlan`, `promisePlanProfile`, `promisePlanProfile_stream_eq`, `promisePlanProfile_incentive_compatible`, and `essentialQuittingGame_isUniformEquilibriumPayoff`. | Soundness & completeness of exact V-polytope vertex enumeration (`polytopes.py`) proved in full; behavioral uniform equilibrium realization proved for terminating promise plans under normalized quitting payoffs (`quit m m ≤ 0`, `multiQuit m ≤ 0`, nonpositive active-player continuation), alongside `exists_threat_quitProb_indifferent` for strictly negative self-quit threats. |

For #10, [polytopes.py](../src/uniform_lab/polytopes.py) takes the hull
of a quit row and one convex component at a time. A point in that hull
mixes the row with one continuation in that component. `ratConvexHull_clipGenerators_eq`,
`ratConvexHull_erase_of_mem`, and `essentialB_component_eq_ratConvexHull_clip`
verify this exact V-polytope vertex enumeration (halfspace clipping, redundant
vertex pruning, and single-component `T_i` correspondence) directly in Lean 4.
