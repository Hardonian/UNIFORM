# Cardozo frontier handoff

**CLOSED — 0 sorry** · 2026-12-26 · Lean 4.36.0 · baseline `f7ad9bf`

All **573** named lemmas and theorems across **20** Frontier Lean modules are **CLOSED (`0 sorry`)** and satisfy `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (`0` disallowed axioms across every constant in `Uniform.Frontier.*`). Every previously open declaration (`local_label_degree_comparison`, `exists_strict_floor_of_priceMinimum`, `exists_safeProductProposition_of_not_vanishingTreeError`, `exists_uniform_equilibrium_absorbing_finite`, and `exists_uniform_equilibrium_quitting_finite`) is unconditionally proved, completing the formalization of Marcos Cardozo (*Uniform equilibrium in absorbing games with finitely many players*, Dec 2026, `arXiv:2612.27766v1`). An isolated, statement-only companion module [`CardozoQuittingSPE2026.lean`](CardozoQuittingSPE2026.lean) (`0` `sorry`, `0` `axiom`) is also included for Cardozo's companion paper (*Subgame Perfect Equilibria in Finite Quitting Games*, Dec 2026, `arXiv:2612.27767v1`). The default library and examples remain strictly isolated per Gate 2 of `scripts/check_examples_gates.sh`.

## What is proved

* **Base absorbing model, low-player cases, and finite-tree test** ([`AbsorbingModel`](Cardozo/AbsorbingModel.lean), [`ExitDecomposition`](Cardozo/ExitDecomposition.lean), [`GeneralNPlayer`](Cardozo/GeneralNPlayer.lean), [`TwoAndThreePlayer`](Cardozo/TwoAndThreePlayer.lean)): exact alignment with UNIFORM's `Uniform.MathEconLib991` UG1–UG4 stochastic-game interface; unconditional proofs for at-most-one-player absorbing games, at-most-two-player binary quitting games, three-player L-shaped games, and the four-player Solan–Vieille period-2 canary (`ε > 128/6475`); deviator identification, statistical monitoring, punishment, and the two-controller first-floor contradiction (`two_controllers_harm_third_at_floor`).
* **Semialgebraic limiting minmax and fixed-depth tree price** ([`LimitingMinmax`](Cardozo/LimitingMinmax.lean), [`TreePrice`](Cardozo/TreePrice.lean), [`ProtectedProduct`](Cardozo/ProtectedProduct.lean), [`SafeLabels`](Cardozo/SafeLabels.lean), [`LabelTransport`](Cardozo/LabelTransport.lean)): one-dimensional Tarski–Seidenberg projection for `exists_limiting_minmax`; Lipschitz continuity and `2h · hazard` one-step AuxNash descent of the fixed-depth `treePrice`; enumeration and protection of `safeLabels`; and finite ball-cover persistence (`persistent_of_firstLoss`, `strict_floor_of_local_count`).
* **Open-set Brouwer degree on bounded open subsets** ([`BrouwerDegree`](Cardozo/BrouwerDegree.lean), [`CubeDegree`](Cardozo/CubeDegree.lean), [`OpenSetDegree`](Cardozo/OpenSetDegree.lean)): simplicial Kuhn degree extended to arbitrary bounded open sets (`openDeg`, `finiteOpenDeg`) via piecewise-linear cutoff extension on refined grids, proving no-zero vanishing (`finiteOpenDeg_eq_zero_of_no_zero`), excision (`finiteOpenDeg_excision`), disjoint additivity (`finiteOpenDeg_union_disjoint`, `finiteOpenDeg_biUnion_disjoint`), homotopy invariance (`finiteOpenDeg_homotopy`), global displacement normalization (`finiteOpenDeg_displacement_bigBox`), and linear point-root degree `+1` (`finiteOpenDeg_sub_const`).
* **Fixed-depth block-motion signal trees and wall descent** ([`BlockMotion`](Cardozo/BlockMotion.lean)): Kolmogorov `L^2` maximal inequality on stopping probabilities, minimal-support neighbor extraction (`IsMinimalNeighbor`), fixed-depth multi-block trees padded by safe leaves, Cardozo §3.4 Lemmas 2 & 3 (`lemma_motion_descent`, `lemma_motion_regular`, `lemma_limit_regular`), and wall regularity with uniform decrease step `wallDecrease G h > 0` (`wall_descent_and_uniform_decrease`).
* **Multi-controller exclusion at nonregular points** ([`MultiController`](Cardozo/MultiController.lean)): `IsInMany` dichotomy (`many_dichotomy`), Cardozo §4.3 Lemmas 4 & 5 (`lemma_lottery_localMin`, `lemma_pair_localMin`), mountain-pass sublevel topology (`sublevel_ball_subset_component`, `regular_incidence`, `sublevelComponent_pathConnected`, `connectLevels_sInf_props`, `clopen_contradicts_sInf_connect`), and Proposition 1 (`multiController_regular`).
* **Perturbed score field, limiting graph, and isolator degree `+1`** ([`PerturbedField`](Cardozo/PerturbedField.lean), [`LimitingGraph`](Cardozo/LimitingGraph.lean), [`PerturbedGame`](Cardozo/PerturbedGame.lean)): water-filling simplex projection (`simplexProj`, `rowProj`), Cardozo §6 perturbed score field (`perturbedScore`, `perturbedMap`, Equations (6)–(7), joint continuity), Cardozo §7.1 limiting graph (`InLimitingGraph`, positive-hazard AuxNash reduction, Equations (8)–(9)), §7.2 collapse of nonregular safe limits into `strictLabels` (`safe_inLimitingGraph_mem_strictLabels`), and §7.3 Proposition 2 (`strictLabel_isolator_degree_one`, proving unique root `rowToAmb x*` and local degree `+1` on pairwise-disjoint `L^∞` isolators).
* **Target-component degree excision and first-loss comparison** ([`FirstLoss`](Cardozo/FirstLoss.lean), [`CardozoAbsorbing2026`](CardozoAbsorbing2026.lean)): global degree `+1` (`global_perturbedMap_degree_one`), clamped output map `outMap`, target-component degree `degInto`, local constancy (`degInto_local_const`, `degInto_const_on_component`), exact count `degInto = (strictLabels ... u_H).card` at component minimizers (`degInto_at_minComponent`), `0 < (strictLabels ... D).card` (`strictLabels_card_pos_of_priceMinimum`), finite occupied-component reduction (`badComps_finite_occupied`), and excised mountain-pass residual comparison (`firstLossComparison_of_priceMinimum`, `cardozo_local_label_degree_comparison`), closing `local_label_degree_comparison`, `exists_uniform_equilibrium_absorbing_finite`, and `exists_uniform_equilibrium_quitting_finite`.
* **Companion quitting-game SPE frontier specification** ([`CardozoQuittingSPE2026`](CardozoQuittingSPE2026.lean)): isolated statement-only (`Prop`) definitions for Cardozo's companion paper `arXiv:2612.27767v1` (`CardozoQuittingSPEAtMostFourStmt`, `CardozoQuittingSPEFivePlayerCounterexampleStmt`, `CardozoQuittingSPESoloQuitPreferenceStmt`) together with `subgameDelivers_iff_update`.

## Closed target statements (`CardozoAbsorbing2026.lean`)

All five declarations that were previously open (`T330`, `T331`, `T333`, `T334`, `T335` in the baseline snapshot; now `T567`, `T568`, `T570`, `T571`, `T572`) are closed with `0` `sorry` and depend only on `[propext, Classical.choice, Quot.sound]`.

### T567 · `local_label_degree_comparison`

**CLOSED (`0 sorry`)** · [CardozoAbsorbing2026.lean:44](CardozoAbsorbing2026.lean#L44)

```lean
theorem local_label_degree_comparison
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (h W : ℝ) (D : I → ℝ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (_hf : FirstFloor G s₀ ℓ h)
    (_hexit : ∃ b, 0 < exitProb G s₀ b)
    (_hsafe : ∃ x, IsSafeProduct G s₀ x ∧ ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j) :
    0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card ∧
      FirstLossComparison (priceBox G ℓ h) (fun E => treePrice G s₀ ℓ E h W)
        (strictLabels G s₀ (safeLabels G s₀ ℓ))
```

### T568 · `exists_strict_floor_of_priceMinimum`

**CLOSED (`0 sorry`)** · [CardozoAbsorbing2026.lean:67](CardozoAbsorbing2026.lean#L67)

```lean
theorem exists_strict_floor_of_priceMinimum
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (h W : ℝ) (D : I → ℝ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hf : FirstFloor G s₀ ℓ h) :
    ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)
```

### T570 · `exists_safeProductProposition_of_not_vanishingTreeError`

**CLOSED (`0 sorry`)** · [CardozoAbsorbing2026.lean:113](CardozoAbsorbing2026.lean#L113)

```lean
theorem exists_safeProductProposition_of_not_vanishingTreeError
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (hp : ¬ HasVanishingTreeError G s₀ ℓ) :
    SafeProductProposition G s₀ ℓ
```

### T571 · `exists_uniform_equilibrium_absorbing_finite`

**CLOSED (`0 sorry`)** · [CardozoAbsorbing2026.lean:125](CardozoAbsorbing2026.lean#L125)

```lean
theorem exists_uniform_equilibrium_absorbing_finite
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v
```

### T572 · `exists_uniform_equilibrium_quitting_finite`

**CLOSED (`0 sorry`)** · [CardozoAbsorbing2026.lean:138](CardozoAbsorbing2026.lean#L138)

```lean
theorem exists_uniform_equilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v
```

## Independent checks

Each command ran from `lean/`. Every single `.lean` file in `lean/Uniform/Frontier/` passes direct `lake env lean` invocation and Lake's full mathlib standard linter set with `0` warnings and `0` errors.

| Command | Exit | Warnings | Errors |
|---|---:|---:|---:|
| `lake env lean Uniform/Frontier/Cardozo/AbsorbingModel.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/BlockMotion.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/BrouwerDegree.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/CubeDegree.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/ExitDecomposition.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/FirstLoss.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/GeneralNPlayer.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/LabelTransport.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/LimitingGraph.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/LimitingMinmax.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/MultiController.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/OpenSetDegree.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/PerturbedField.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/PerturbedGame.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/ProtectedProduct.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/SafeLabels.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/TreePrice.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/TwoAndThreePlayer.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/CardozoAbsorbing2026.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/CardozoQuittingSPE2026.lean` | 0 | 0 | 0 |

The case-sensitive forbidden-token scan (`\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe)\b`) across all 20 `.lean` files in `lean/Uniform/Frontier/` has **0 matches**. No external library imports were added; all `Uniform.MathEconLib991*` imports refer to pre-existing modules in this repository.

### `cd lean && lake build Uniform.Frontier.CardozoAbsorbing2026`

Exit 0 (`0` warnings, `0` errors)

```text
✔ [5240/5243] Built Uniform.Frontier.Cardozo.FirstLoss (9.4s)
✔ [5242/5243] Built Uniform.Frontier.CardozoAbsorbing2026 (10s)
Build completed successfully (5243 jobs).
```

### `cd lean && lake build Uniform.Frontier.CardozoQuittingSPE2026`

Exit 0 (`0` warnings, `0` errors)

```text
✔ [3770/3771] Built Uniform.Frontier.CardozoQuittingSPE2026 (8.2s)
Build completed successfully (3771 jobs).
```

## Dependency DAG

Each row lists the IDs of its Frontier prerequisites across all 20 modules (**573** named lemmas and theorems, **1,507** DAG edges, **0** open nodes). The audit traverses constants in Lean's elaborated proof terms and types (including private lemmas and definitions) to the next named lemma or theorem.
### [Cardozo/AbsorbingModel.lean](Cardozo/AbsorbingModel.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T001 | [60](Cardozo/AbsorbingModel.lean#L60) | `CardozoAbsorbing2026.quittingGame_isAbsorbingGame` | CLOSED (0-sorry) | — |
| T002 | [101](Cardozo/AbsorbingModel.lean#L101) | `payoff_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | — |
| T003 | [109](Cardozo/AbsorbingModel.lean#L109) | `abs_absorbingPayoff_le_payoffBound` | CLOSED (0-sorry) | — |
| T004 | [115](Cardozo/AbsorbingModel.lean#L115) | `stage_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T002 |
| T005 | [138](Cardozo/AbsorbingModel.lean#L138) | `stream_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T004 |
| T006 | [145](Cardozo/AbsorbingModel.lean#L145) | `average_stream_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T005 |
| T007 | [156](Cardozo/AbsorbingModel.lean#L156) | `discounted_stream_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T005 |
| T008 | [183](Cardozo/AbsorbingModel.lean#L183) | `stayProb_nonneg` | CLOSED (0-sorry) | — |
| T009 | [189](Cardozo/AbsorbingModel.lean#L189) | `stayProb_add_sum_erase` | CLOSED (0-sorry) | — |
| T010 | [197](Cardozo/AbsorbingModel.lean#L197) | `exitProb_eq_sum_erase` | CLOSED (0-sorry) | T009 |
| T011 | [205](Cardozo/AbsorbingModel.lean#L205) | `stayProb_le_one` | CLOSED (0-sorry) | T009 |
| T012 | [214](Cardozo/AbsorbingModel.lean#L214) | `exitProb_nonneg` | CLOSED (0-sorry) | T010 |
| T013 | [221](Cardozo/AbsorbingModel.lean#L221) | `exitProb_le_one` | CLOSED (0-sorry) | T008 |
| T014 | [228](Cardozo/AbsorbingModel.lean#L228) | `stayProb_add_exitProb` | CLOSED (0-sorry) | — |
| T015 | [236](Cardozo/AbsorbingModel.lean#L236) | `exitProb_eq_zero_iff_pure` | CLOSED (0-sorry) | T009, T010 |
| T016 | [265](Cardozo/AbsorbingModel.lean#L265) | `abs_exitReward_le_exitProb_mul_payoffBound` | CLOSED (0-sorry) | T003, T010 |
| T017 | [280](Cardozo/AbsorbingModel.lean#L280) | `exitReward_eq_zero_of_exitProb_eq_zero` | CLOSED (0-sorry) | T016 |
| T018 | [303](Cardozo/AbsorbingModel.lean#L303) | `stationaryProfile_live` | CLOSED (0-sorry) | — |
| T019 | [311](Cardozo/AbsorbingModel.lean#L311) | `jointLaw_stationaryProfile_live` | CLOSED (0-sorry) | T018 |
| T020 | [398](Cardozo/AbsorbingModel.lean#L398) | `abs_liveMean_le_payoffBound` | CLOSED (0-sorry) | — |
| T021 | [403](Cardozo/AbsorbingModel.lean#L403) | `hazard_nonneg` | CLOSED (0-sorry) | T012 |
| T022 | [410](Cardozo/AbsorbingModel.lean#L410) | `hazard_le_one` | CLOSED (0-sorry) | T013 |
| T023 | [415](Cardozo/AbsorbingModel.lean#L415) | `abs_expectedExitReward_le_hazard_mul_payoffBound` | CLOSED (0-sorry) | T016 |
| T024 | [433](Cardozo/AbsorbingModel.lean#L433) | `expectedExitReward_eq_zero_of_isSafeProduct` | CLOSED (0-sorry) | T023 |
| T025 | [441](Cardozo/AbsorbingModel.lean#L441) | `soloHazard_nonneg` | CLOSED (0-sorry) | T021 |
| T026 | [447](Cardozo/AbsorbingModel.lean#L447) | `soloHazard_le_one` | CLOSED (0-sorry) | T022 |
| T027 | [452](Cardozo/AbsorbingModel.lean#L452) | `soloScore_eq_sub` | CLOSED (0-sorry) | — |
| T028 | [465](Cardozo/AbsorbingModel.lean#L465) | `soloScore_anti_z` | CLOSED (0-sorry) | T025, T027 |
| T029 | [476](Cardozo/AbsorbingModel.lean#L476) | `expect_soloLiveMean_eq_liveMean` | CLOSED (0-sorry) | — |
| T030 | [485](Cardozo/AbsorbingModel.lean#L485) | `expect_soloHazard_eq_hazard` | CLOSED (0-sorry) | — |
| T031 | [493](Cardozo/AbsorbingModel.lean#L493) | `soloHazard_eq_zero_of_isSafeProduct_of_pos` | CLOSED (0-sorry) | T025, T030 |
| T032 | [524](Cardozo/AbsorbingModel.lean#L524) | `delivers_average_of_live` | CLOSED (0-sorry) | T006 |
| T033 | [547](Cardozo/AbsorbingModel.lean#L547) | `isUniformEquilibriumPayoff_extend_iff` | CLOSED (0-sorry) | T032 |
| T034 | [571](Cardozo/AbsorbingModel.lean#L571) | `eq_absorbingPayoff_of_isUniformEquilibriumPayoff` | CLOSED (0-sorry) | T006 |

### [Cardozo/BlockMotion.lean](Cardozo/BlockMotion.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T035 | [59](Cardozo/BlockMotion.lean#L59) | `listVarSum_nonneg` | CLOSED (0-sorry) | — |
| T036 | [65](Cardozo/BlockMotion.lean#L65) | `finDist_expect_sum` | CLOSED (0-sorry) | — |
| T037 | [72](Cardozo/BlockMotion.lean#L72) | `finDist_expect_sub` | CLOSED (0-sorry) | — |
| T038 | [78](Cardozo/BlockMotion.lean#L78) | `listExceedProb_nonneg` | CLOSED (0-sorry) | — |
| T039 | [89](Cardozo/BlockMotion.lean#L89) | `listExceedProb_le_one` | CLOSED (0-sorry) | — |
| T040 | [99](Cardozo/BlockMotion.lean#L99) | `listFinalSq_eq` | CLOSED (0-sorry) | — |
| T041 | [116](Cardozo/BlockMotion.lean#L116) | `mul_listExceedProb_le` | CLOSED (0-sorry) | T035, T040 |
| T042 | [133](Cardozo/BlockMotion.lean#L133) | `listExceedProb_zero_le` | CLOSED (0-sorry) | T040, T041 |
| T043 | [154](Cardozo/BlockMotion.lean#L154) | `expect_productD_coord` | CLOSED (0-sorry) | — |
| T044 | [187](Cardozo/BlockMotion.lean#L187) | `branchRow_nil` | CLOSED (0-sorry) | — |
| T045 | [192](Cardozo/BlockMotion.lean#L192) | `branchRow_append_singleton` | CLOSED (0-sorry) | — |
| T046 | [200](Cardozo/BlockMotion.lean#L200) | `branchRow_suffix` | CLOSED (0-sorry) | T045, T248 |
| T047 | [230](Cardozo/BlockMotion.lean#L230) | `branchRow_values` | CLOSED (0-sorry) | T044, T046, T248 |
| T048 | [254](Cardozo/BlockMotion.lean#L254) | `soloExpect_exit_add_stay_mul` | CLOSED (0-sorry) | T027, T528 |
| T049 | [263](Cardozo/BlockMotion.lean#L263) | `add_soloScore_mono` | CLOSED (0-sorry) | T026, T027 |
| T050 | [270](Cardozo/BlockMotion.lean#L270) | `add_soloScore_le_of_safe_of_ge` | CLOSED (0-sorry) | T023, T025, T027, T028 |
| T051 | [287](Cardozo/BlockMotion.lean#L287) | `oneStepResp_le_of_safe_of_ge` | CLOSED (0-sorry) | T050 |
| T052 | [293](Cardozo/BlockMotion.lean#L293) | `oneStepResp_le_max_of_safe` | CLOSED (0-sorry) | T051, T271 |
| T053 | [304](Cardozo/BlockMotion.lean#L304) | `safeLeaf_eq_prependRow` | CLOSED (0-sorry) | — |
| T054 | [310](Cardozo/BlockMotion.lean#L310) | `safeLeaf_values` | CLOSED (0-sorry) | T024, T053, T530 |
| T055 | [324](Cardozo/BlockMotion.lean#L324) | `safeLeaf_bestResp_ge` | CLOSED (0-sorry) | T053, T271, T273, T530 |
| T056 | [335](Cardozo/BlockMotion.lean#L335) | `safeLeaf_bestResp_le` | CLOSED (0-sorry) | T051, T053, T271, T530 |
| T057 | [353](Cardozo/BlockMotion.lean#L353) | `padTree_values` | CLOSED (0-sorry) | T024, T051, T271, T530 |
| T058 | [378](Cardozo/BlockMotion.lean#L378) | `TreeGap.base_lower_two_h` | CLOSED (0-sorry) | T246 |
| T059 | [413](Cardozo/BlockMotion.lean#L413) | `replaceSub_empty` | CLOSED (0-sorry) | — |
| T060 | [418](Cardozo/BlockMotion.lean#L418) | `replaceSub_singleton` | CLOSED (0-sorry) | — |
| T061 | [426](Cardozo/BlockMotion.lean#L426) | `replaceSub_insert` | CLOSED (0-sorry) | — |
| T062 | [440](Cardozo/BlockMotion.lean#L440) | `mixSub_insert` | CLOSED (0-sorry) | — |
| T063 | [451](Cardozo/BlockMotion.lean#L451) | `soloRow_mixSub_of_notMem` | CLOSED (0-sorry) | — |
| T064 | [460](Cardozo/BlockMotion.lean#L460) | `soloRow_mixSub_erase` | CLOSED (0-sorry) | — |
| T065 | [469](Cardozo/BlockMotion.lean#L469) | `expect_mixSub_eq_powerset_sum` | CLOSED (0-sorry) | T059, T061, T062, T063, T276 |
| T066 | [530](Cardozo/BlockMotion.lean#L530) | `abs_neighborReceipt_le` | CLOSED (0-sorry) | T023 |
| T067 | [537](Cardozo/BlockMotion.lean#L537) | `hazard_mixSub_minimal` | CLOSED (0-sorry) | T065 |
| T068 | [552](Cardozo/BlockMotion.lean#L552) | `expectedExitReward_mixSub_minimal` | CLOSED (0-sorry) | T024, T065, T067 |
| T069 | [574](Cardozo/BlockMotion.lean#L574) | `soloHazard_mixSub_le_of_ne_singleton` | CLOSED (0-sorry) | T022, T031, T061, T063, T064, T065 |
| T070 | [691](Cardozo/BlockMotion.lean#L691) | `abs_soloScore_mixSub_sub_le` | CLOSED (0-sorry) | T012, T013, T016, T059, T064, T065 |
| T071 | [807](Cardozo/BlockMotion.lean#L807) | `motionStepScale_pos` | CLOSED (0-sorry) | — |
| T072 | [813](Cardozo/BlockMotion.lean#L813) | `motionStepScale_lt_half` | CLOSED (0-sorry) | — |
| T073 | [821](Cardozo/BlockMotion.lean#L821) | `wallDecrease_pos` | CLOSED (0-sorry) | T071 |
| T074 | [870](Cardozo/BlockMotion.lean#L870) | `schedIncList_mean_zero` | CLOSED (0-sorry) | — |
| T075 | [901](Cardozo/BlockMotion.lean#L901) | `schedTree_bestResp_bound` | CLOSED (0-sorry) | T008, T025, T027, T047, T048 |
| T076 | [1032](Cardozo/BlockMotion.lean#L1032) | `schedTree_compliance_diff_le` | CLOSED (0-sorry) | T008, T011, T036, T037, T038, T043, T047, T178, T246, T247, T249 |
| T077 | [1259](Cardozo/BlockMotion.lean#L1259) | `unflagged_replicate_values` | CLOSED (0-sorry) | T530 |
| T078 | [1284](Cardozo/BlockMotion.lean#L1284) | `unflaggedTree_append` | CLOSED (0-sorry) | — |
| T079 | [1292](Cardozo/BlockMotion.lean#L1292) | `schedBench_append` | CLOSED (0-sorry) | — |
| T080 | [1299](Cardozo/BlockMotion.lean#L1299) | `schedIncList_append` | CLOSED (0-sorry) | T079 |
| T081 | [1310](Cardozo/BlockMotion.lean#L1310) | `listVarSum_append` | CLOSED (0-sorry) | — |
| T082 | [1321](Cardozo/BlockMotion.lean#L1321) | `schedBench_replicate` | CLOSED (0-sorry) | T529 |
| T083 | [1346](Cardozo/BlockMotion.lean#L1346) | `listVarSum_schedIncList_replicate_le` | CLOSED (0-sorry) | T023, T025, T027, T030, T066, T069, T082 |
| T084 | [1470](Cardozo/BlockMotion.lean#L1470) | `lemma_motion_descent` | CLOSED (0-sorry) | T023, T027, T031, T038, T042, T049, T050, T056, T058, T060, T066, T067, T068, T070, T072, T074, T075, T076, T077, T078, T079, T080, T081, T082, T083, T246, T531, T532, T537 |
| T085 | [2355](Cardozo/BlockMotion.lean#L2355) | `lemma_motion_regular_with_map` | CLOSED (0-sorry) | T066, T071, T072, T084 |
| T086 | [2539](Cardozo/BlockMotion.lean#L2539) | `lemma_motion_regular` | CLOSED (0-sorry) | T085 |
| T087 | [2562](Cardozo/BlockMotion.lean#L2562) | `tendsto_sum_finset` | CLOSED (0-sorry) | — |
| T088 | [2573](Cardozo/BlockMotion.lean#L2573) | `tendsto_prod_finset` | CLOSED (0-sorry) | — |
| T089 | [2584](Cardozo/BlockMotion.lean#L2584) | `finset_prod_le_one` | CLOSED (0-sorry) | — |
| T090 | [2599](Cardozo/BlockMotion.lean#L2599) | `lemma_limit_regular` | CLOSED (0-sorry) | T012, T013, T016, T017, T021, T027, T059, T060, T086, T087, T088, T089 |
| T091 | [3136](Cardozo/BlockMotion.lean#L3136) | `wall_descent_and_uniform_decrease` | CLOSED (0-sorry) | T027, T059, T060, T066, T071, T072, T084, T086 |

### [Cardozo/BrouwerDegree.lean](Cardozo/BrouwerDegree.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T092 | [52](Cardozo/BrouwerDegree.lean#L52) | `poly_ne_zero_eventually_ne_zero_zeroPlus` | CLOSED (0-sorry) | — |
| T093 | [68](Cardozo/BrouwerDegree.lean#L68) | `poly_sign_const_zeroPlus` | CLOSED (0-sorry) | T092 |
| T094 | [102](Cardozo/BrouwerDegree.lean#L102) | `perturb_linear_poly_ne_zero` | CLOSED (0-sorry) | — |
| T095 | [119](Cardozo/BrouwerDegree.lean#L119) | `eval_perturb_linear_poly` | CLOSED (0-sorry) | — |
| T096 | [141](Cardozo/BrouwerDegree.lean#L141) | `det_homMat_eq_det_edgeMat` | CLOSED (0-sorry) | — |
| T097 | [203](Cardozo/BrouwerDegree.lean#L203) | `homMat_mulVec_eq_iff` | CLOSED (0-sorry) | — |
| T098 | [229](Cardozo/BrouwerDegree.lean#L229) | `eval_baryPoly` | CLOSED (0-sorry) | T095 |
| T099 | [236](Cardozo/BrouwerDegree.lean#L236) | `baryPoly_ne_zero` | CLOSED (0-sorry) | T094 |
| T100 | [278](Cardozo/BrouwerDegree.lean#L278) | `perturbVec_not_in_affineHull_of_det_zero` | CLOSED (0-sorry) | T092, T094, T095 |
| T101 | [322](Cardozo/BrouwerDegree.lean#L322) | `sgnZ_neg` | CLOSED (0-sorry) | — |
| T102 | [326](Cardozo/BrouwerDegree.lean#L326) | `sgnZ_mul` | CLOSED (0-sorry) | — |
| T103 | [352](Cardozo/BrouwerDegree.lean#L352) | `simplexValDeg_eq_eventually` | CLOSED (0-sorry) | T093, T098, T099, T100 |
| T104 | [439](Cardozo/BrouwerDegree.lean#L439) | `det_submatrix_fullHomMat` | CLOSED (0-sorry) | — |
| T105 | [479](Cardozo/BrouwerDegree.lean#L479) | `fullHomMat_mulVec_cramer` | CLOSED (0-sorry) | T104 |
| T106 | [503](Cardozo/BrouwerDegree.lean#L503) | `sum_faceValDeg_eq_zero` | CLOSED (0-sorry) | T097, T102, T103, T104, T105 |
| T107 | [852](Cardozo/BrouwerDegree.lean#L852) | `finRotate_apply_last` | CLOSED (0-sorry) | — |
| T108 | [855](Cardozo/BrouwerDegree.lean#L855) | `finRotate_apply_castSucc` | CLOSED (0-sorry) | — |
| T109 | [859](Cardozo/BrouwerDegree.lean#L859) | `finRotate_symm_apply_zero` | CLOSED (0-sorry) | T107 |
| T110 | [863](Cardozo/BrouwerDegree.lean#L863) | `finRotate_symm_apply_succ` | CLOSED (0-sorry) | T108 |
| T111 | [868](Cardozo/BrouwerDegree.lean#L868) | `kuhnNeighbor_involutive` | CLOSED (0-sorry) | T107, T109 |
| T112 | [910](Cardozo/BrouwerDegree.lean#L910) | `kuhnNeighbor_face_vertices` | CLOSED (0-sorry) | T107, T108, T109, T110 |
| T113 | [976](Cardozo/BrouwerDegree.lean#L976) | `kuhnNeighbor_sign` | CLOSED (0-sorry) | — |
| T114 | [1015](Cardozo/BrouwerDegree.lean#L1015) | `norm_perturbVec_le` | CLOSED (0-sorry) | — |
| T115 | [1025](Cardozo/BrouwerDegree.lean#L1025) | `simplexValDeg_eq_zero_of_ball` | CLOSED (0-sorry) | T097, T103, T114 |
| T116 | [1086](Cardozo/BrouwerDegree.lean#L1086) | `permExtendZero_zero` | CLOSED (0-sorry) | — |
| T117 | [1088](Cardozo/BrouwerDegree.lean#L1088) | `permExtendZero_succ` | CLOSED (0-sorry) | — |
| T118 | [1091](Cardozo/BrouwerDegree.lean#L1091) | `permExtendZero_symm_zero` | CLOSED (0-sorry) | — |
| T119 | [1094](Cardozo/BrouwerDegree.lean#L1094) | `permExtendZero_symm_succ` | CLOSED (0-sorry) | — |
| T120 | [1097](Cardozo/BrouwerDegree.lean#L1097) | `permExtendZero_mul` | CLOSED (0-sorry) | — |
| T121 | [1102](Cardozo/BrouwerDegree.lean#L1102) | `permExtendZero_one` | CLOSED (0-sorry) | — |
| T122 | [1106](Cardozo/BrouwerDegree.lean#L1106) | `permExtendZero_swap` | CLOSED (0-sorry) | — |
| T123 | [1122](Cardozo/BrouwerDegree.lean#L1122) | `sign_permExtendZero` | CLOSED (0-sorry) | T120, T121, T122 |
| T124 | [1135](Cardozo/BrouwerDegree.lean#L1135) | `permExtendLast_last` | CLOSED (0-sorry) | — |
| T125 | [1139](Cardozo/BrouwerDegree.lean#L1139) | `permExtendLast_castSucc` | CLOSED (0-sorry) | — |
| T126 | [1143](Cardozo/BrouwerDegree.lean#L1143) | `sign_permExtendLast` | CLOSED (0-sorry) | T123 |
| T127 | [1148](Cardozo/BrouwerDegree.lean#L1148) | `sum_eq_zero_of_neg_involution` | CLOSED (0-sorry) | — |
| T128 | [1168](Cardozo/BrouwerDegree.lean#L1168) | `cellDeg_homotopy_eq` | CLOSED (0-sorry) | T106, T109, T111, T112, T113, T123, T124, T125, T126, T127 |
| T129 | [1553](Cardozo/BrouwerDegree.lean#L1553) | `sum_kuhnBary` | CLOSED (0-sorry) | — |
| T130 | [1562](Cardozo/BrouwerDegree.lean#L1562) | `sum_kuhnBary_gt` | CLOSED (0-sorry) | — |
| T131 | [1599](Cardozo/BrouwerDegree.lean#L1599) | `homMat_kuhnPt_mulVec_kuhnBary` | CLOSED (0-sorry) | T097, T129, T130 |
| T132 | [1618](Cardozo/BrouwerDegree.lean#L1618) | `det_homMat_kuhnPt` | CLOSED (0-sorry) | T096 |
| T133 | [1667](Cardozo/BrouwerDegree.lean#L1667) | `det_homMat_kuhnPt_ne_zero` | CLOSED (0-sorry) | T132 |
| T134 | [1684](Cardozo/BrouwerDegree.lean#L1684) | `norm_canonPt_sub_le` | CLOSED (0-sorry) | — |
| T135 | [1717](Cardozo/BrouwerDegree.lean#L1717) | `threshList_pairwise` | CLOSED (0-sorry) | — |
| T136 | [1721](Cardozo/BrouwerDegree.lean#L1721) | `threshList_length_ge_two` | CLOSED (0-sorry) | — |
| T137 | [1733](Cardozo/BrouwerDegree.lean#L1733) | `mem_threshList_bounds` | CLOSED (0-sorry) | — |
| T138 | [1744](Cardozo/BrouwerDegree.lean#L1744) | `threshList_getElem_zero` | CLOSED (0-sorry) | T135, T136, T137 |
| T139 | [1757](Cardozo/BrouwerDegree.lean#L1757) | `threshList_getElem_last` | CLOSED (0-sorry) | T135, T136, T137 |
| T140 | [1783](Cardozo/BrouwerDegree.lean#L1783) | `norm_plInterp_sub_le` | CLOSED (0-sorry) | T134, T135, T136, T138, T139 |
| T141 | [1845](Cardozo/BrouwerDegree.lean#L1845) | `plInterp_eq_simplex_affine` | CLOSED (0-sorry) | T135, T136, T137 |
| T142 | [2155](Cardozo/BrouwerDegree.lean#L2155) | `parentPerm_key_lt` | CLOSED (0-sorry) | — |
| T143 | [2193](Cardozo/BrouwerDegree.lean#L2193) | `perm_eq_of_strictAnti` | CLOSED (0-sorry) | — |
| T144 | [2236](Cardozo/BrouwerDegree.lean#L2236) | `kuhnPt_fine_mem_coarse` | CLOSED (0-sorry) | T142 |
| T145 | [2293](Cardozo/BrouwerDegree.lean#L2293) | `kuhnBary_pos_iff` | CLOSED (0-sorry) | — |
| T146 | [2342](Cardozo/BrouwerDegree.lean#L2342) | `cellDeg_refine_plInterp` | CLOSED (0-sorry) | T092, T094, T095, T097, T102, T103, T129, T131, T132, T133, T136, T141, T142, T143, T144, T145 |

### [Cardozo/CubeDegree.lean](Cardozo/CubeDegree.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T147 | [26](Cardozo/CubeDegree.lean#L26) | `simplexValDeg_identity` | CLOSED (0-sorry) | T103, T131, T132, T133, T143, T145 |
| T148 | [79](Cardozo/CubeDegree.lean#L79) | `cellDeg_identity` | CLOSED (0-sorry) | T147 |
| T149 | [90](Cardozo/CubeDegree.lean#L90) | `simplexValDeg_zero_of_sign` | CLOSED (0-sorry) | T097, T103 |
| T150 | [115](Cardozo/CubeDegree.lean#L115) | `mem_degreeCells` | CLOSED (0-sorry) | — |
| T151 | [119](Cardozo/CubeDegree.lean#L119) | `kuhnNeighbor_step` | CLOSED (0-sorry) | — |
| T152 | [124](Cardozo/CubeDegree.lean#L124) | `cellDeg_displacement` | CLOSED (0-sorry) | T128, T148, T149, T150, T151 |
| T153 | [185](Cardozo/CubeDegree.lean#L185) | `degreeCells_bounds` | CLOSED (0-sorry) | T150 |
| T154 | [207](Cardozo/CubeDegree.lean#L207) | `cube_fixedPoint` | CLOSED (0-sorry) | T115, T152, T153 |
| T155 | [234](Cardozo/CubeDegree.lean#L234) | `finite_fixedPoint` | CLOSED (0-sorry) | T154 |

### [Cardozo/ExitDecomposition.lean](Cardozo/ExitDecomposition.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T156 | [56](Cardozo/ExitDecomposition.lean#L56) | `stage_succ_live_eq` | CLOSED (0-sorry) | T004 |
| T157 | [82](Cardozo/ExitDecomposition.lean#L82) | `stage_succ_live_update_eq` | CLOSED (0-sorry) | T156 |
| T158 | [100](Cardozo/ExitDecomposition.lean#L100) | `cumStage_zero` | CLOSED (0-sorry) | — |
| T159 | [106](Cardozo/ExitDecomposition.lean#L106) | `average_stream_eq_cumStage_div` | CLOSED (0-sorry) | — |
| T160 | [111](Cardozo/ExitDecomposition.lean#L111) | `cumStage_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T004 |
| T161 | [121](Cardozo/ExitDecomposition.lean#L121) | `cumStage_succ_live` | CLOSED (0-sorry) | T156 |
| T162 | [153](Cardozo/ExitDecomposition.lean#L153) | `centeredCum_zero` | CLOSED (0-sorry) | T158 |
| T163 | [159](Cardozo/ExitDecomposition.lean#L159) | `centeredCum_succ_live` | CLOSED (0-sorry) | T014, T161 |
| T164 | [191](Cardozo/ExitDecomposition.lean#L191) | `stage_stationary_history_indep` | CLOSED (0-sorry) | — |
| T165 | [216](Cardozo/ExitDecomposition.lean#L216) | `stream_stationary_succ_live` | CLOSED (0-sorry) | T019, T156, T164 |
| T166 | [244](Cardozo/ExitDecomposition.lean#L244) | `stream_stationary_safe_eq` | CLOSED (0-sorry) | T019, T024, T165 |
| T167 | [258](Cardozo/ExitDecomposition.lean#L258) | `stream_stationary_pos_hazard_eq` | CLOSED (0-sorry) | T019, T165 |
| T168 | [279](Cardozo/ExitDecomposition.lean#L279) | `sum_one_sub_pow_le_inv` | CLOSED (0-sorry) | — |
| T169 | [293](Cardozo/ExitDecomposition.lean#L293) | `abs_average_stationary_sub_receipt_le` | CLOSED (0-sorry) | T020, T022, T023, T167, T168 |
| T170 | [353](Cardozo/ExitDecomposition.lean#L353) | `discounted_stationary_live_eq_cardozo_ratio` | CLOSED (0-sorry) | T019, T021, T165 |
| T171 | [428](Cardozo/ExitDecomposition.lean#L428) | `centeredCum_le_of_step_potential` | CLOSED (0-sorry) | T008, T162, T163 |
| T172 | [466](Cardozo/ExitDecomposition.lean#L466) | `average_update_stationary_le` | CLOSED (0-sorry) | T014, T018, T159, T171 |
| T173 | [542](Cardozo/ExitDecomposition.lean#L542) | `exists_slack_of_bestSoloReceiptLe` | CLOSED (0-sorry) | T020, T023, T025, T027, T172 |
| T174 | [623](Cardozo/ExitDecomposition.lean#L623) | `exists_nat_threshold_of_const_div` | CLOSED (0-sorry) | — |
| T175 | [642](Cardozo/ExitDecomposition.lean#L642) | `isUniformEquilibrium_of_stationary_safe` | CLOSED (0-sorry) | T020, T033, T166, T173, T174 |
| T176 | [679](Cardozo/ExitDecomposition.lean#L679) | `isUniformEquilibrium_of_stationary_pos_hazard` | CLOSED (0-sorry) | T023, T033, T169, T173, T174 |
| T177 | [745](Cardozo/ExitDecomposition.lean#L745) | `postHistory_eq_nil_of_length` | CLOSED (0-sorry) | — |
| T178 | [754](Cardozo/ExitDecomposition.lean#L754) | `postHistory_cons_of_le` | CLOSED (0-sorry) | — |
| T179 | [770](Cardozo/ExitDecomposition.lean#L770) | `stage_update_shiftProfile_eq` | CLOSED (0-sorry) | T177, T178 |

### [Cardozo/FirstLoss.lean](Cardozo/FirstLoss.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T180 | [39](Cardozo/FirstLoss.lean#L39) | `global_perturbedMap_degree_one` | CLOSED (0-sorry) | T408, T432, T441, T443, T447, T448, T458, T492 |
| T181 | [59](Cardozo/FirstLoss.lean#L59) | `minComponent_not_priceDescentAt` | CLOSED (0-sorry) | T393 |
| T182 | [96](Cardozo/FirstLoss.lean#L96) | `continuous_outMap` | CLOSED (0-sorry) | T447, T448, T459, T488 |
| T183 | [114](Cardozo/FirstLoss.lean#L114) | `outMap_mem_priceBox` | CLOSED (0-sorry) | T447, T448 |
| T184 | [122](Cardozo/FirstLoss.lean#L122) | `outMap_of_isSafeProduct` | CLOSED (0-sorry) | T024, T447, T448, T457, T529 |
| T185 | [132](Cardozo/FirstLoss.lean#L132) | `outMap_at_inLimitingGraph` | CLOSED (0-sorry) | T021, T184, T294, T447, T448, T457, T536 |
| T186 | [161](Cardozo/FirstLoss.lean#L161) | `isCompact_limitingGraphAmb` | CLOSED (0-sorry) | T289, T458 |
| T187 | [221](Cardozo/FirstLoss.lean#L221) | `sublevelComponent_clopen_open_and_min` | CLOSED (0-sorry) | T393 |
| T188 | [287](Cardozo/FirstLoss.lean#L287) | `isBounded_targetOpen` | CLOSED (0-sorry) | T441, T447, T448 |
| T189 | [292](Cardozo/FirstLoss.lean#L292) | `isOpen_targetOpen` | CLOSED (0-sorry) | T182, T183, T440, T447, T448 |
| T190 | [309](Cardozo/FirstLoss.lean#L309) | `disjoint_frontier_union_of_disjoint_open` | CLOSED (0-sorry) | — |
| T191 | [335](Cardozo/FirstLoss.lean#L335) | `ambBall_subset_ambClosedBall` | CLOSED (0-sorry) | — |
| T192 | [339](Cardozo/FirstLoss.lean#L339) | `degInto_eq_of_frontier_no_zero` | CLOSED (0-sorry) | T188, T408, T432, T439, T447, T448, T491 |
| T193 | [426](Cardozo/FirstLoss.lean#L426) | `degInto_local_const` | CLOSED (0-sorry) | T182, T183, T185, T187, T188, T189, T190, T192, T289, T408, T432, T435, T439, T440, T442, T447, T448, T458, T462, T491, T492 |
| T194 | [674](Cardozo/FirstLoss.lean#L674) | `degInto_const_on_component` | CLOSED (0-sorry) | T188, T193, T408, T432, T447, T448 |
| T195 | [726](Cardozo/FirstLoss.lean#L726) | `degInto_at_minComponent` | CLOSED (0-sorry) | T181, T182, T184, T185, T187, T188, T189, T191, T193, T289, T408, T432, T435, T438, T442, T447, T448, T458, T462, T492, T495, T498, T499, T501, T502, T505, T506, T509 |
| T196 | [922](Cardozo/FirstLoss.lean#L922) | `strictLabels_card_pos_of_priceMinimum` | CLOSED (0-sorry) | T180, T183, T188, T193, T195, T283, T408, T432, T436, T441, T447, T448 |
| T197 | [961](Cardozo/FirstLoss.lean#L961) | `wallDecrease_le_sInf_connectLevels` | CLOSED (0-sorry) | T071, T091, T396, T400, T526, T540 |
| T198 | [1048](Cardozo/FirstLoss.lean#L1048) | `badComps_finite_occupied` | CLOSED (0-sorry) | T393 |
| T199 | [1134](Cardozo/FirstLoss.lean#L1134) | `targetOpen_deg_decomp_isolators` | CLOSED (0-sorry) | T182, T184, T188, T189, T190, T191, T408, T432, T435, T437, T438, T440, T442, T447, T448, T458, T492, T495, T499, T500, T501, T502, T506 |
| T200 | [1293](Cardozo/FirstLoss.lean#L1293) | `nonregular_boundary_produces_witness` | CLOSED (0-sorry) | T091, T182, T183, T185, T186, T187, T188, T189, T190, T193, T194, T195, T198, T199, T289, T399, T400, T408, T432, T434, T435, T439, T440, T442, T447, T448, T458, T462, T491, T492, T498, T499, T500, T501, T502, T505, T509, T526 |
| T201 | [1802](Cardozo/FirstLoss.lean#L1802) | `firstLossComparison_of_priceMinimum` | CLOSED (0-sorry) | T071, T073, T091, T182, T183, T185, T186, T187, T188, T189, T193, T197, T198, T200, T289, T393, T394, T395, T396, T397, T399, T400, T408, T432, T434, T447, T448, T462, T492, T526 |
| T202 | [2236](Cardozo/FirstLoss.lean#L2236) | `cardozo_local_label_degree_comparison` | CLOSED (0-sorry) | T196, T201 |

### [Cardozo/GeneralNPlayer.lean](Cardozo/GeneralNPlayer.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T203 | [73](Cardozo/GeneralNPlayer.lean#L73) | `jointLaw_liveRowProfile` | CLOSED (0-sorry) | — |
| T204 | [81](Cardozo/GeneralNPlayer.lean#L81) | `condJointLaw_update_liveRowProfile` | CLOSED (0-sorry) | — |
| T205 | [97](Cardozo/GeneralNPlayer.lean#L97) | `abs_cumStage_le` | CLOSED (0-sorry) | — |
| T206 | [107](Cardozo/GeneralNPlayer.lean#L107) | `hasDerivAt_finset_prod` | CLOSED (0-sorry) | — |
| T207 | [174](Cardozo/GeneralNPlayer.lean#L174) | `exp_le_one_add_add_sq` | CLOSED (0-sorry) | — |
| T208 | [196](Cardozo/GeneralNPlayer.lean#L196) | `potU_pos` | CLOSED (0-sorry) | — |
| T209 | [199](Cardozo/GeneralNPlayer.lean#L199) | `potU_le` | CLOSED (0-sorry) | — |
| T210 | [205](Cardozo/GeneralNPlayer.lean#L205) | `potV_nonneg` | CLOSED (0-sorry) | — |
| T211 | [212](Cardozo/GeneralNPlayer.lean#L212) | `mul_le_potV` | CLOSED (0-sorry) | — |
| T212 | [222](Cardozo/GeneralNPlayer.lean#L222) | `potV_step_le` | CLOSED (0-sorry) | T207 |
| T213 | [350](Cardozo/GeneralNPlayer.lean#L350) | `liveDriftSum_nil` | CLOSED (0-sorry) | — |
| T214 | [354](Cardozo/GeneralNPlayer.lean#L354) | `liveDriftSum_cons_self` | CLOSED (0-sorry) | — |
| T215 | [388](Cardozo/GeneralNPlayer.lean#L388) | `centeredCum_eq_liveEndDrift_add_sum_exitExcess` | CLOSED (0-sorry) | T158, T163 |
| T216 | [433](Cardozo/GeneralNPlayer.lean#L433) | `abs_exitExcess_le` | CLOSED (0-sorry) | T008, T012, T014, T016 |
| T217 | [465](Cardozo/GeneralNPlayer.lean#L465) | `potVEnd_nonneg` | CLOSED (0-sorry) | T008, T012, T210 |
| T218 | [476](Cardozo/GeneralNPlayer.lean#L476) | `mul_liveDrift_le_potVEnd` | CLOSED (0-sorry) | T008, T012, T014, T211, T214 |
| T219 | [520](Cardozo/GeneralNPlayer.lean#L520) | `hasPunishment_of_hasUpperMinmax` | CLOSED (0-sorry) | T008, T014, T204, T208, T209, T212, T214, T215, T216, T217, T218 |
| T220 | [732](Cardozo/GeneralNPlayer.lean#L732) | `exists_two_guarantees_of_hasLowerMinmax` | CLOSED (0-sorry) | T022, T023, T025, T026, T027, T031, T206 |
| T221 | [1428](Cardozo/GeneralNPlayer.lean#L1428) | `iidExp_le_iidExp` | CLOSED (0-sorry) | — |
| T222 | [1434](Cardozo/GeneralNPlayer.lean#L1434) | `iidExp_const` | CLOSED (0-sorry) | — |
| T223 | [1441](Cardozo/GeneralNPlayer.lean#L1441) | `iidExp_add` | CLOSED (0-sorry) | — |
| T224 | [1449](Cardozo/GeneralNPlayer.lean#L1449) | `iidExp_mul_const` | CLOSED (0-sorry) | — |
| T225 | [1457](Cardozo/GeneralNPlayer.lean#L1457) | `iidExp_id_of_mean_zero` | CLOSED (0-sorry) | — |
| T226 | [1466](Cardozo/GeneralNPlayer.lean#L1466) | `iidExp_sq_le` | CLOSED (0-sorry) | T222, T223, T224, T225 |
| T227 | [1492](Cardozo/GeneralNPlayer.lean#L1492) | `iidExp_pow4_le` | CLOSED (0-sorry) | T221, T222, T223, T224, T225, T226 |
| T228 | [1567](Cardozo/GeneralNPlayer.lean#L1567) | `iidExp_exceed_le` | CLOSED (0-sorry) | T221, T224, T227 |
| T229 | [1586](Cardozo/GeneralNPlayer.lean#L1586) | `sum_inv_sq_Icc_le` | CLOSED (0-sorry) | — |
| T230 | [1653](Cardozo/GeneralNPlayer.lean#L1653) | `monDriftSum_nil` | CLOSED (0-sorry) | — |
| T231 | [1657](Cardozo/GeneralNPlayer.lean#L1657) | `monDriftSum_cons_self` | CLOSED (0-sorry) | — |
| T232 | [1695](Cardozo/GeneralNPlayer.lean#L1695) | `firstAlarm_cons_of_some` | CLOSED (0-sorry) | — |
| T233 | [1701](Cardozo/GeneralNPlayer.lean#L1701) | `firstAlarm_eq_none_iff_pred` | CLOSED (0-sorry) | — |
| T234 | [1722](Cardozo/GeneralNPlayer.lean#L1722) | `firstAlarm_append_of_some` | CLOSED (0-sorry) | T232 |
| T235 | [1742](Cardozo/GeneralNPlayer.lean#L1742) | `stage_update_monitoringProfile_of_alarm` | CLOSED (0-sorry) | T234 |
| T236 | [1781](Cardozo/GeneralNPlayer.lean#L1781) | `condJointLaw_update_monitoringProfile_none` | CLOSED (0-sorry) | — |
| T237 | [1798](Cardozo/GeneralNPlayer.lean#L1798) | `abs_cumStage_mon_sub_supp_le` | CLOSED (0-sorry) | T008, T011, T161, T205, T221, T222, T231, T233, T235, T236 |
| T238 | [2211](Cardozo/GeneralNPlayer.lean#L2211) | `abs_cumStage_mon_sub_stat_le` | CLOSED (0-sorry) | T008, T011, T019, T161, T205, T221, T222, T231, T233 |
| T239 | [2519](Cardozo/GeneralNPlayer.lean#L2519) | `cumStage_supp_update_le` | CLOSED (0-sorry) | T008, T012, T014, T016, T020, T023, T025, T026, T027, T031, T161, T179, T231, T233, T235, T236 |
| T240 | [2791](Cardozo/GeneralNPlayer.lean#L2791) | `isUniformEquilibrium_of_safe_play` | CLOSED (0-sorry) | T020, T029, T033, T159, T166, T174, T228, T229, T237, T238, T239 |
| T241 | [2978](Cardozo/GeneralNPlayer.lean#L2978) | `continuous_prodWeight_sum` | CLOSED (0-sorry) | — |
| T242 | [3008](Cardozo/GeneralNPlayer.lean#L3008) | `continuous_soloProdWeight_sum` | CLOSED (0-sorry) | — |
| T243 | [3040](Cardozo/GeneralNPlayer.lean#L3040) | `productD_soloRow_pmf_eq` | CLOSED (0-sorry) | — |
| T244 | [3055](Cardozo/GeneralNPlayer.lean#L3055) | `exists_safe_play_of_safeProductProposition` | CLOSED (0-sorry) | T028, T241, T242, T243 |
| T245 | [3221](Cardozo/GeneralNPlayer.lean#L3221) | `exists_uniform_equilibrium_of_safeProductProposition` | CLOSED (0-sorry) | T219, T240, T244 |
| T246 | [3288](Cardozo/GeneralNPlayer.lean#L3288) | `treeStayProb_nonneg` | CLOSED (0-sorry) | T008 |
| T247 | [3297](Cardozo/GeneralNPlayer.lean#L3297) | `treeStayProb_le_one` | CLOSED (0-sorry) | T011, T246 |
| T248 | [3308](Cardozo/GeneralNPlayer.lean#L3308) | `treePayoff_succ` | CLOSED (0-sorry) | — |
| T249 | [3317](Cardozo/GeneralNPlayer.lean#L3317) | `abs_treePayoff_le` | CLOSED (0-sorry) | T008, T014, T016, T248 |
| T250 | [3337](Cardozo/GeneralNPlayer.lean#L3337) | `deviator_identification_bound` | CLOSED (0-sorry) | — |
| T251 | [3702](Cardozo/GeneralNPlayer.lean#L3702) | `leafHistFrom_length` | CLOSED (0-sorry) | — |
| T252 | [3710](Cardozo/GeneralNPlayer.lean#L3710) | `leafHistFrom_inj` | CLOSED (0-sorry) | — |
| T253 | [3761](Cardozo/GeneralNPlayer.lean#L3761) | `leafMass_nonneg` | CLOSED (0-sorry) | T008 |
| T254 | [3768](Cardozo/GeneralNPlayer.lean#L3768) | `leafMassDev_nonneg` | CLOSED (0-sorry) | T008 |
| T255 | [3777](Cardozo/GeneralNPlayer.lean#L3777) | `leafMassPair_nonneg` | CLOSED (0-sorry) | T008 |
| T256 | [3787](Cardozo/GeneralNPlayer.lean#L3787) | `sum_fin_succ_fun` | CLOSED (0-sorry) | — |
| T257 | [3802](Cardozo/GeneralNPlayer.lean#L3802) | `sum_leafMass_eq_treeStayProb` | CLOSED (0-sorry) | T256 |
| T258 | [3814](Cardozo/GeneralNPlayer.lean#L3814) | `sum_leafMassPair_le_one` | CLOSED (0-sorry) | T011, T255, T256 |
| T259 | [3839](Cardozo/GeneralNPlayer.lean#L3839) | `productD_solo_mul_solo` | CLOSED (0-sorry) | — |
| T260 | [3857](Cardozo/GeneralNPlayer.lean#L3857) | `leafMassDev_mul_leafMassDev` | CLOSED (0-sorry) | T259 |
| T261 | [3899](Cardozo/GeneralNPlayer.lean#L3899) | `behLeafExpect_le_const` | CLOSED (0-sorry) | T008, T011 |
| T262 | [3914](Cardozo/GeneralNPlayer.lean#L3914) | `behLeafExpect_add` | CLOSED (0-sorry) | — |
| T263 | [3938](Cardozo/GeneralNPlayer.lean#L3938) | `behLeafExpect_mul_const` | CLOSED (0-sorry) | — |
| T264 | [3959](Cardozo/GeneralNPlayer.lean#L3959) | `behLeafExpect_mono` | CLOSED (0-sorry) | T008 |
| T265 | [3972](Cardozo/GeneralNPlayer.lean#L3972) | `exists_purePlan_ge_behLeafExpect` | CLOSED (0-sorry) | T008, T256 |
| T266 | [4028](Cardozo/GeneralNPlayer.lean#L4028) | `stage_update_treePunProfile_of_leaf` | CLOSED (0-sorry) | T251, T252 |
| T267 | [4078](Cardozo/GeneralNPlayer.lean#L4078) | `abs_cumStage_tree_sub_treePayoff_le` | CLOSED (0-sorry) | T008, T014, T016, T161, T205, T248 |
| T268 | [4176](Cardozo/GeneralNPlayer.lean#L4176) | `cumStage_update_tree_le` | CLOSED (0-sorry) | T008, T014, T016, T161 |
| T269 | [4282](Cardozo/GeneralNPlayer.lean#L4282) | `exists_uniform_equilibrium_of_mu_zero` | CLOSED (0-sorry) | T033, T159, T174, T179, T205, T219, T246, T249, T250, T251, T253, T254, T255, T257, T258, T260, T261, T262, T263, T264, T265, T266, T267, T268 |
| T270 | [4593](Cardozo/GeneralNPlayer.lean#L4593) | `oneStepResp_eq_sup'_linear` | CLOSED (0-sorry) | T027 |
| T271 | [4601](Cardozo/GeneralNPlayer.lean#L4601) | `oneStepResp_mono` | CLOSED (0-sorry) | T026, T270 |
| T272 | [4613](Cardozo/GeneralNPlayer.lean#L4613) | `abs_oneStepResp_sub_le` | CLOSED (0-sorry) | T025, T026, T270 |
| T273 | [4641](Cardozo/GeneralNPlayer.lean#L4641) | `le_oneStepResp_of_hasLowerMinmax` | CLOSED (0-sorry) | T271 |
| T274 | [4664](Cardozo/GeneralNPlayer.lean#L4664) | `exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy` | CLOSED (0-sorry) | T245, T269 |
| T275 | [4692](Cardozo/GeneralNPlayer.lean#L4692) | `unique_safe_reply` | CLOSED (0-sorry) | T025, T031 |
| T276 | [4734](Cardozo/GeneralNPlayer.lean#L4734) | `expect_rareSwitch` | CLOSED (0-sorry) | — |
| T277 | [4751](Cardozo/GeneralNPlayer.lean#L4751) | `soloRow_rareSwitch` | CLOSED (0-sorry) | — |
| T278 | [4765](Cardozo/GeneralNPlayer.lean#L4765) | `expect_two_switches` | CLOSED (0-sorry) | T276, T277 |
| T279 | [4774](Cardozo/GeneralNPlayer.lean#L4774) | `switchPolynomial_zero` | CLOSED (0-sorry) | — |
| T280 | [4779](Cardozo/GeneralNPlayer.lean#L4779) | `switchPolynomial_continuous` | CLOSED (0-sorry) | — |
| T281 | [4784](Cardozo/GeneralNPlayer.lean#L4784) | `two_controllers_harm_third_at_floor` | CLOSED (0-sorry) | T023, T027, T273, T275, T277, T278, T279, T280 |

### [Cardozo/LabelTransport.lean](Cardozo/LabelTransport.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T282 | [40](Cardozo/LabelTransport.lean#L40) | `persistent_of_firstLoss` | CLOSED (0-sorry) | — |
| T283 | [90](Cardozo/LabelTransport.lean#L90) | `top_minComponent` | CLOSED (0-sorry) | — |
| T284 | [110](Cardozo/LabelTransport.lean#L110) | `strict_floor_of_local_count` | CLOSED (0-sorry) | T282, T283, T520 |

### [Cardozo/LimitingGraph.lean](Cardozo/LimitingGraph.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T285 | [35](Cardozo/LimitingGraph.lean#L35) | `finset_tendsto_sum` | CLOSED (0-sorry) | — |
| T286 | [47](Cardozo/LimitingGraph.lean#L47) | `finset_tendsto_prod` | CLOSED (0-sorry) | — |
| T287 | [59](Cardozo/LimitingGraph.lean#L59) | `finset_tendsto_inf'` | CLOSED (0-sorry) | — |
| T288 | [72](Cardozo/LimitingGraph.lean#L72) | `eventually_all_finset` | CLOSED (0-sorry) | — |
| T289 | [101](Cardozo/LimitingGraph.lean#L101) | `exists_inLimitingGraph_subseq` | CLOSED (0-sorry) | T285, T458 |
| T290 | [135](Cardozo/LimitingGraph.lean#L135) | `isSafe_and_controller_of_lineDepart_eq_zero` | CLOSED (0-sorry) | T030, T372, T479 |
| T291 | [195](Cardozo/LimitingGraph.lean#L195) | `tendsto_productD_expect_of_pmf` | CLOSED (0-sorry) | T285, T286 |
| T292 | [206](Cardozo/LimitingGraph.lean#L206) | `tendsto_soloRow_pmf_of_pmf` | CLOSED (0-sorry) | — |
| T293 | [217](Cardozo/LimitingGraph.lean#L217) | `abs_testScore_and_errSq_le` | CLOSED (0-sorry) | T012, T013, T016, T020 |
| T294 | [294](Cardozo/LimitingGraph.lean#L294) | `auxNash_of_inLimitingGraph_of_pos_hazard` | CLOSED (0-sorry) | T027, T270, T285, T288, T290, T291, T292, T293, T463, T473, T480, T483, T486, T529 |
| T295 | [440](Cardozo/LimitingGraph.lean#L440) | `safe_limit_soloScore_le_and_owner_tie` | CLOSED (0-sorry) | T024, T027, T285, T288, T290, T291, T292, T293, T461, T463, T473, T480, T486 |
| T296 | [577](Cardozo/LimitingGraph.lean#L577) | `prod_one_sub_approx` | CLOSED (0-sorry) | — |
| T297 | [621](Cardozo/LimitingGraph.lean#L621) | `expect_opponent_perturbation` | CLOSED (0-sorry) | — |
| T298 | [662](Cardozo/LimitingGraph.lean#L662) | `binding_floor_inactive_step` | CLOSED (0-sorry) | T020, T023, T025, T027, T296, T297, T369, T463, T468, T473, T486 |
| T299 | [1323](Cardozo/LimitingGraph.lean#L1323) | `binding_floor_score_ge` | CLOSED (0-sorry) | T012, T013, T016, T017, T020, T027, T036, T037, T285, T288, T290, T293, T295, T298, T369, T375, T463, T468, T473, T479, T480, T486, T487, T525 |
| T300 | [1977](Cardozo/LimitingGraph.lean#L1977) | `safe_limit_rates` | CLOSED (0-sorry) | T021, T023, T090, T287, T288, T291, T292, T295, T299, T463, T470, T472, T473, T474 |

### [Cardozo/LimitingMinmax.lean](Cardozo/LimitingMinmax.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T301 | [62](Cardozo/LimitingMinmax.lean#L62) | `coeff_polyTrunc` | CLOSED (0-sorry) | — |
| T302 | [77](Cardozo/LimitingMinmax.lean#L77) | `natDegree_polyTrunc_le` | CLOSED (0-sorry) | T301 |
| T303 | [85](Cardozo/LimitingMinmax.lean#L85) | `map_polyTrunc` | CLOSED (0-sorry) | T301 |
| T304 | [91](Cardozo/LimitingMinmax.lean#L91) | `polyTrunc_eq_self_of_natDegree_lt` | CLOSED (0-sorry) | T301 |
| T305 | [113](Cardozo/LimitingMinmax.lean#L113) | `pseudoRemAux_coeff_zero_above` | CLOSED (0-sorry) | — |
| T306 | [137](Cardozo/LimitingMinmax.lean#L137) | `natDegree_pseudoRem_lt` | CLOSED (0-sorry) | T305 |
| T307 | [146](Cardozo/LimitingMinmax.lean#L146) | `pseudoRemAux_spec` | CLOSED (0-sorry) | — |
| T308 | [163](Cardozo/LimitingMinmax.lean#L163) | `pseudoRem_spec` | CLOSED (0-sorry) | T307 |
| T309 | [178](Cardozo/LimitingMinmax.lean#L178) | `signOf_eq_lt` | CLOSED (0-sorry) | — |
| T310 | [181](Cardozo/LimitingMinmax.lean#L181) | `signOf_eq_eq` | CLOSED (0-sorry) | — |
| T311 | [187](Cardozo/LimitingMinmax.lean#L187) | `signOf_eq_gt` | CLOSED (0-sorry) | — |
| T312 | [193](Cardozo/LimitingMinmax.lean#L193) | `signOf_mul_eq` | CLOSED (0-sorry) | T309, T310, T311 |
| T313 | [218](Cardozo/LimitingMinmax.lean#L218) | `signOf_pow_eq` | CLOSED (0-sorry) | T312 |
| T314 | [225](Cardozo/LimitingMinmax.lean#L225) | `signOf_eq_of_mul_eq` | CLOSED (0-sorry) | T309, T310, T311, T312 |
| T315 | [237](Cardozo/LimitingMinmax.lean#L237) | `signOf_neg_eq` | CLOSED (0-sorry) | T312 |
| T316 | [240](Cardozo/LimitingMinmax.lean#L240) | `signOf_const_of_no_zero_Icc` | CLOSED (0-sorry) | T309, T311 |
| T317 | [255](Cardozo/LimitingMinmax.lean#L255) | `poly_strictMono_of_deriv_pos` | CLOSED (0-sorry) | — |
| T318 | [270](Cardozo/LimitingMinmax.lean#L270) | `poly_strictAnti_of_deriv_neg` | CLOSED (0-sorry) | T317 |
| T319 | [281](Cardozo/LimitingMinmax.lean#L281) | `poly_eventually_sign_atTop` | CLOSED (0-sorry) | T309, T311 |
| T320 | [306](Cardozo/LimitingMinmax.lean#L306) | `poly_eventually_sign_atBot` | CLOSED (0-sorry) | T319 |
| T321 | [344](Cardozo/LimitingMinmax.lean#L344) | `isSemialg_univ` | CLOSED (0-sorry) | — |
| T322 | [349](Cardozo/LimitingMinmax.lean#L349) | `isSemialg_empty` | CLOSED (0-sorry) | T321 |
| T323 | [352](Cardozo/LimitingMinmax.lean#L352) | `isSemialg_union` | CLOSED (0-sorry) | — |
| T324 | [357](Cardozo/LimitingMinmax.lean#L357) | `isSemialg_biInter` | CLOSED (0-sorry) | T321 |
| T325 | [369](Cardozo/LimitingMinmax.lean#L369) | `isSemialg_biUnion` | CLOSED (0-sorry) | T322, T323 |
| T326 | [381](Cardozo/LimitingMinmax.lean#L381) | `isSemialg_polyNeg` | CLOSED (0-sorry) | — |
| T327 | [388](Cardozo/LimitingMinmax.lean#L388) | `isSemialg_polyZero` | CLOSED (0-sorry) | T326 |
| T328 | [397](Cardozo/LimitingMinmax.lean#L397) | `isSemialg_polyLe` | CLOSED (0-sorry) | — |
| T329 | [404](Cardozo/LimitingMinmax.lean#L404) | `isSemialg_polyGe` | CLOSED (0-sorry) | T326 |
| T330 | [411](Cardozo/LimitingMinmax.lean#L411) | `isSemialg_polySign` | CLOSED (0-sorry) | T309, T310, T311, T326, T327 |
| T331 | [423](Cardozo/LimitingMinmax.lean#L423) | `evalParam_coeff` | CLOSED (0-sorry) | — |
| T332 | [427](Cardozo/LimitingMinmax.lean#L427) | `evalParam_natDegree_le` | CLOSED (0-sorry) | — |
| T333 | [432](Cardozo/LimitingMinmax.lean#L432) | `evalParam_derivative` | CLOSED (0-sorry) | — |
| T334 | [443](Cardozo/LimitingMinmax.lean#L443) | `mem_paramRootSet_iff` | CLOSED (0-sorry) | — |
| T335 | [464](Cardozo/LimitingMinmax.lean#L464) | `sortedRoots_pairwise` | CLOSED (0-sorry) | — |
| T336 | [468](Cardozo/LimitingMinmax.lean#L468) | `pairwise_lt_getElem_iff` | CLOSED (0-sorry) | — |
| T337 | [480](Cardozo/LimitingMinmax.lean#L480) | `mem_sortedRoots_iff` | CLOSED (0-sorry) | — |
| T338 | [495](Cardozo/LimitingMinmax.lean#L495) | `samplePtsAux_length` | CLOSED (0-sorry) | — |
| T339 | [499](Cardozo/LimitingMinmax.lean#L499) | `samplePts_length` | CLOSED (0-sorry) | T338 |
| T340 | [503](Cardozo/LimitingMinmax.lean#L503) | `samplePtsAux_ge_head` | CLOSED (0-sorry) | — |
| T341 | [518](Cardozo/LimitingMinmax.lean#L518) | `samplePtsAux_pairwise` | CLOSED (0-sorry) | T340 |
| T342 | [533](Cardozo/LimitingMinmax.lean#L533) | `samplePts_pairwise` | CLOSED (0-sorry) | T340, T341 |
| T343 | [541](Cardozo/LimitingMinmax.lean#L541) | `samplePtsAux_getElem_even` | CLOSED (0-sorry) | T338 |
| T344 | [551](Cardozo/LimitingMinmax.lean#L551) | `samplePts_getElem_odd` | CLOSED (0-sorry) | T338, T339, T343 |
| T345 | [559](Cardozo/LimitingMinmax.lean#L559) | `mem_samplePts_of_mem` | CLOSED (0-sorry) | T339, T344 |
| T346 | [570](Cardozo/LimitingMinmax.lean#L570) | `signVec_eq_of_no_root_Icc` | CLOSED (0-sorry) | T316, T334, T337 |
| T347 | [590](Cardozo/LimitingMinmax.lean#L590) | `exists_samplePt_same_cell` | CLOSED (0-sorry) | T340 |
| T348 | [648](Cardozo/LimitingMinmax.lean#L648) | `signVec_mem_signTable` | CLOSED (0-sorry) | T335, T345, T346, T347 |
| T349 | [659](Cardozo/LimitingMinmax.lean#L659) | `exists_real_of_mem_signTable` | CLOSED (0-sorry) | — |
| T350 | [674](Cardozo/LimitingMinmax.lean#L674) | `samplePts_even_mem_openCell` | CLOSED (0-sorry) | T336, T339, T342, T344 |
| T351 | [690](Cardozo/LimitingMinmax.lean#L690) | `openCell_no_root` | CLOSED (0-sorry) | T336 |
| T352 | [711](Cardozo/LimitingMinmax.lean#L711) | `mem_openCell_or_mem_roots` | CLOSED (0-sorry) | T336 |
| T353 | [772](Cardozo/LimitingMinmax.lean#L772) | `pairwise_lt_eq_map_of_order_bij` | CLOSED (0-sorry) | — |
| T354 | [832](Cardozo/LimitingMinmax.lean#L832) | `signTable_eq_of_root_bij` | CLOSED (0-sorry) | T335, T339, T344, T350, T353 |
| T355 | [895](Cardozo/LimitingMinmax.lean#L895) | `poly_openCell_of_deriv_pos` | CLOSED (0-sorry) | T309, T311, T317, T319, T320, T339, T350 |
| T356 | [1053](Cardozo/LimitingMinmax.lean#L1053) | `poly_openCell_of_deriv_neg` | CLOSED (0-sorry) | T309, T311, T355 |
| T357 | [1100](Cardozo/LimitingMinmax.lean#L1100) | `signTable_eq_of_subset` | CLOSED (0-sorry) | T310, T319, T334, T335, T336, T337, T339, T344, T346, T348, T349, T350, T351, T353, T354 |
| T358 | [1297](Cardozo/LimitingMinmax.lean#L1297) | `signTable_eq_of_lower_closure` | CLOSED (0-sorry) | T301, T302, T308, T309, T310, T311, T312, T313, T314, T315, T319, T331, T334, T335, T336, T337, T339, T344, T346, T348, T349, T350, T351, T352, T353, T354, T355, T356, T357 |
| T359 | [2222](Cardozo/LimitingMinmax.lean#L2222) | `exists_semialg_partition_signTable` | CLOSED (0-sorry) | T301, T302, T304, T306, T324, T330, T331, T334, T337, T358 |
| T360 | [2378](Cardozo/LimitingMinmax.lean#L2378) | `eval_evalParam_finSuccEquiv` | CLOSED (0-sorry) | — |
| T361 | [2400](Cardozo/LimitingMinmax.lean#L2400) | `isSemialg_eq_signSet` | CLOSED (0-sorry) | T311 |
| T362 | [2426](Cardozo/LimitingMinmax.lean#L2426) | `isSemialg_exists_finset_sign` | CLOSED (0-sorry) | T325, T348, T349, T359, T360 |
| T363 | [2462](Cardozo/LimitingMinmax.lean#L2462) | `isSemialg_proj` | CLOSED (0-sorry) | T325, T361, T362 |
| T364 | [2486](Cardozo/LimitingMinmax.lean#L2486) | `isSemialg_proj_iter` | CLOSED (0-sorry) | T363 |
| T365 | [2590](Cardozo/LimitingMinmax.lean#L2590) | `isSemialg_one_eventually_const` | CLOSED (0-sorry) | T316, T360, T361 |
| T366 | [2662](Cardozo/LimitingMinmax.lean#L2662) | `soloScore_add_u_eq` | CLOSED (0-sorry) | — |
| T367 | [2679](Cardozo/LimitingMinmax.lean#L2679) | `isSemialg_upper_minmax_set` | CLOSED (0-sorry) | T324, T327, T328, T329, T364 |
| T368 | [2807](Cardozo/LimitingMinmax.lean#L2807) | `exists_limiting_minmax` | CLOSED (0-sorry) | T020, T021, T023, T365, T366, T367 |

### [Cardozo/MultiController.lean](Cardozo/MultiController.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T369 | [50](Cardozo/MultiController.lean#L50) | `abs_productD_expect_sub_le` | CLOSED (0-sorry) | — |
| T370 | [116](Cardozo/MultiController.lean#L116) | `abs_soloScore_sub_le_of_pmf_close` | CLOSED (0-sorry) | T012, T013, T016, T369 |
| T371 | [164](Cardozo/MultiController.lean#L164) | `pure_or_exists_pos_le_half` | CLOSED (0-sorry) | — |
| T372 | [196](Cardozo/MultiController.lean#L196) | `eq_pure_of_pmf_eq_one` | CLOSED (0-sorry) | — |
| T373 | [208](Cardozo/MultiController.lean#L208) | `abs_rareSwitch_pmf_sub_le` | CLOSED (0-sorry) | — |
| T374 | [230](Cardozo/MultiController.lean#L230) | `many_dichotomy` | CLOSED (0-sorry) | T021, T276, T278, T371, T372, T373 |
| T375 | [349](Cardozo/MultiController.lean#L349) | `expect_productD_two_coords` | CLOSED (0-sorry) | T043 |
| T376 | [386](Cardozo/MultiController.lean#L386) | `coinVal_abs_le_one` | CLOSED (0-sorry) | — |
| T377 | [396](Cardozo/MultiController.lean#L396) | `coinVal_expect_zero` | CLOSED (0-sorry) | — |
| T378 | [423](Cardozo/MultiController.lean#L423) | `lotNext_zero` | CLOSED (0-sorry) | — |
| T379 | [429](Cardozo/MultiController.lean#L429) | `lotNext_one` | CLOSED (0-sorry) | — |
| T380 | [435](Cardozo/MultiController.lean#L435) | `lotNext_mem_Icc` | CLOSED (0-sorry) | T376 |
| T381 | [454](Cardozo/MultiController.lean#L454) | `lotNext_hit_of_both` | CLOSED (0-sorry) | — |
| T382 | [466](Cardozo/MultiController.lean#L466) | `expect_lotNext_eq` | CLOSED (0-sorry) | T375, T377 |
| T383 | [517](Cardozo/MultiController.lean#L517) | `lotProbInt_zero_of_endpoint` | CLOSED (0-sorry) | T378, T379 |
| T384 | [529](Cardozo/MultiController.lean#L529) | `lotProb_moments` | CLOSED (0-sorry) | T375, T380, T381, T382, T383 |
| T385 | [604](Cardozo/MultiController.lean#L604) | `lotteryTree_values_and_bestResp` | CLOSED (0-sorry) | T012, T014, T017, T031, T047, T048, T054, T380, T382 |
| T386 | [809](Cardozo/MultiController.lean#L809) | `lemma_lottery_localMin` | CLOSED (0-sorry) | T049, T050, T055, T056, T057, T246, T247, T249, T370, T384, T385, T531, T532, T540 |
| T387 | [1079](Cardozo/MultiController.lean#L1079) | `productD_pure_expect` | CLOSED (0-sorry) | — |
| T388 | [1098](Cardozo/MultiController.lean#L1098) | `pure_signal_branch_values` | CLOSED (0-sorry) | T014, T017, T047, T048, T276, T387 |
| T389 | [1246](Cardozo/MultiController.lean#L1246) | `offSupport_signal_score_le` | CLOSED (0-sorry) | T012, T013, T016, T049, T050, T055, T056, T276, T277 |
| T390 | [1334](Cardozo/MultiController.lean#L1334) | `exists_zero_penalty_tree_near` | CLOSED (0-sorry) | T054, T071, T072, T246, T388, T389 |
| T391 | [1618](Cardozo/MultiController.lean#L1618) | `slice_convex_near` | CLOSED (0-sorry) | T057, T072, T388, T389, T390, T531, T532 |
| T392 | [1780](Cardozo/MultiController.lean#L1780) | `lemma_pair_localMin` | CLOSED (0-sorry) | T059, T060, T066, T071, T072, T084, T086, T391, T522, T523, T540, T543 |
| T393 | [2044](Cardozo/MultiController.lean#L2044) | `sublevel_ball_subset_component` | CLOSED (0-sorry) | — |
| T394 | [2059](Cardozo/MultiController.lean#L2059) | `regular_incidence` | CLOSED (0-sorry) | T393 |
| T395 | [2205](Cardozo/MultiController.lean#L2205) | `sublevelComponent_pathConnected` | CLOSED (0-sorry) | T393 |
| T396 | [2311](Cardozo/MultiController.lean#L2311) | `connectLevels_sInf_props` | CLOSED (0-sorry) | T393, T395 |
| T397 | [2373](Cardozo/MultiController.lean#L2373) | `clopen_contradicts_sInf_connect` | CLOSED (0-sorry) | T393, T396 |
| T398 | [2545](Cardozo/MultiController.lean#L2545) | `isOpen_priceDescentAt` | CLOSED (0-sorry) | — |
| T399 | [2552](Cardozo/MultiController.lean#L2552) | `exists_isOpen_inter_strictRegion` | CLOSED (0-sorry) | T027 |
| T400 | [2579](Cardozo/MultiController.lean#L2579) | `mem_closure_strictRegion_le` | CLOSED (0-sorry) | T027 |
| T401 | [2603](Cardozo/MultiController.lean#L2603) | `multiController_regular` | CLOSED (0-sorry) | T071, T091, T374, T386, T392, T394, T395, T396, T397, T398, T399, T400, T540 |

### [Cardozo/OpenSetDegree.lean](Cardozo/OpenSetDegree.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T402 | [39](Cardozo/OpenSetDegree.lean#L39) | `basePt_mem_cubeSet` | CLOSED (0-sorry) | — |
| T403 | [45](Cardozo/OpenSetDegree.lean#L45) | `kuhnPt_mem_cubeSet` | CLOSED (0-sorry) | — |
| T404 | [54](Cardozo/OpenSetDegree.lean#L54) | `norm_sub_le_of_mem_cubeSet` | CLOSED (0-sorry) | — |
| T405 | [68](Cardozo/OpenSetDegree.lean#L68) | `dist_le_of_mem_cubeSet` | CLOSED (0-sorry) | T404 |
| T406 | [78](Cardozo/OpenSetDegree.lean#L78) | `cubeSet_fine_subset_parent` | CLOSED (0-sorry) | — |
| T407 | [115](Cardozo/OpenSetDegree.lean#L115) | `mem_refineCells_iff_parentCube` | CLOSED (0-sorry) | — |
| T408 | [142](Cardozo/OpenSetDegree.lean#L142) | `finite_cubes_subset_of_isBounded` | CLOSED (0-sorry) | T402 |
| T409 | [176](Cardozo/OpenSetDegree.lean#L176) | `mem_openCells` | CLOSED (0-sorry) | T408 |
| T410 | [181](Cardozo/OpenSetDegree.lean#L181) | `refineCells_openCells_subset` | CLOSED (0-sorry) | T406, T407, T408, T409 |
| T411 | [190](Cardozo/OpenSetDegree.lean#L190) | `exists_uniform_ball_subset_of_isCompact` | CLOSED (0-sorry) | — |
| T412 | [219](Cardozo/OpenSetDegree.lean#L219) | `prism_face_spatial_mem_both` | CLOSED (0-sorry) | T112 |
| T413 | [246](Cardozo/OpenSetDegree.lean#L246) | `prism_face_time_mem_Icc` | CLOSED (0-sorry) | — |
| T414 | [265](Cardozo/OpenSetDegree.lean#L265) | `cellDeg_openCells_stabilizes` | CLOSED (0-sorry) | T115, T128, T136, T140, T146, T403, T405, T406, T407, T408, T409, T410, T411, T412, T413 |
| T415 | [479](Cardozo/OpenSetDegree.lean#L479) | `openDeg_eq_eventually` | CLOSED (0-sorry) | T408, T414 |
| T416 | [494](Cardozo/OpenSetDegree.lean#L494) | `openDeg_eq_zero_of_no_zero` | CLOSED (0-sorry) | T115, T402, T403, T405, T408, T409, T415 |
| T417 | [534](Cardozo/OpenSetDegree.lean#L534) | `openDeg_excision` | CLOSED (0-sorry) | T115, T403, T405, T408, T409, T415 |
| T418 | [599](Cardozo/OpenSetDegree.lean#L599) | `openDeg_union_disjoint` | CLOSED (0-sorry) | T402, T408, T409, T415 |
| T419 | [679](Cardozo/OpenSetDegree.lean#L679) | `openDeg_congr_set` | CLOSED (0-sorry) | T408 |
| T420 | [686](Cardozo/OpenSetDegree.lean#L686) | `openDeg_biUnion_disjoint` | CLOSED (0-sorry) | T408, T416, T418, T419 |
| T421 | [741](Cardozo/OpenSetDegree.lean#L741) | `openDeg_homotopy` | CLOSED (0-sorry) | T115, T128, T405, T408, T409, T411, T412, T413, T415 |
| T422 | [856](Cardozo/OpenSetDegree.lean#L856) | `simplexValDeg_zero_of_pos_lower` | CLOSED (0-sorry) | T097, T103 |
| T423 | [887](Cardozo/OpenSetDegree.lean#L887) | `isOpen_bigOpenBox` | CLOSED (0-sorry) | — |
| T424 | [890](Cardozo/OpenSetDegree.lean#L890) | `isBounded_bigOpenBox` | CLOSED (0-sorry) | — |
| T425 | [898](Cardozo/OpenSetDegree.lean#L898) | `mem_bigOpenBox_of_Icc` | CLOSED (0-sorry) | — |
| T426 | [902](Cardozo/OpenSetDegree.lean#L902) | `openDeg_displacement_bigBox` | CLOSED (0-sorry) | T149, T150, T152, T402, T403, T408, T409, T415, T422, T423, T424, T425 |
| T427 | [977](Cardozo/OpenSetDegree.lean#L977) | `openDeg_sub_const` | CLOSED (0-sorry) | T408, T417, T423, T424, T425, T426 |
| T428 | [1019](Cardozo/OpenSetDegree.lean#L1019) | `finToPiHomeomorph_apply` | CLOSED (0-sorry) | — |
| T429 | [1022](Cardozo/OpenSetDegree.lean#L1022) | `finToPiHomeomorph_symm_apply` | CLOSED (0-sorry) | — |
| T430 | [1025](Cardozo/OpenSetDegree.lean#L1025) | `norm_finToPiHomeomorph` | CLOSED (0-sorry) | T428 |
| T431 | [1037](Cardozo/OpenSetDegree.lean#L1037) | `dist_finToPiHomeomorph` | CLOSED (0-sorry) | T430 |
| T432 | [1044](Cardozo/OpenSetDegree.lean#L1044) | `isBounded_preimage_finToPi` | CLOSED (0-sorry) | T431 |
| T433 | [1059](Cardozo/OpenSetDegree.lean#L1059) | `symm_zero_iff_finToPi` | CLOSED (0-sorry) | — |
| T434 | [1068](Cardozo/OpenSetDegree.lean#L1068) | `finiteOpenDeg_eq_zero_of_no_zero` | CLOSED (0-sorry) | T408, T416, T432, T433 |
| T435 | [1079](Cardozo/OpenSetDegree.lean#L1079) | `finiteOpenDeg_excision` | CLOSED (0-sorry) | T408, T417, T432, T433 |
| T436 | [1096](Cardozo/OpenSetDegree.lean#L1096) | `finiteOpenDeg_congr_set` | CLOSED (0-sorry) | T408, T432 |
| T437 | [1103](Cardozo/OpenSetDegree.lean#L1103) | `finiteOpenDeg_union_disjoint` | CLOSED (0-sorry) | T408, T418, T419, T432, T433 |
| T438 | [1130](Cardozo/OpenSetDegree.lean#L1130) | `finiteOpenDeg_biUnion_disjoint` | CLOSED (0-sorry) | T408, T432, T434, T436, T437 |
| T439 | [1184](Cardozo/OpenSetDegree.lean#L1184) | `finiteOpenDeg_homotopy` | CLOSED (0-sorry) | T408, T421, T432, T433 |
| T440 | [1207](Cardozo/OpenSetDegree.lean#L1207) | `isOpen_finiteBigOpenBox` | CLOSED (0-sorry) | — |
| T441 | [1210](Cardozo/OpenSetDegree.lean#L1210) | `isBounded_finiteBigOpenBox` | CLOSED (0-sorry) | — |
| T442 | [1219](Cardozo/OpenSetDegree.lean#L1219) | `mem_finiteBigOpenBox_of_Icc` | CLOSED (0-sorry) | — |
| T443 | [1223](Cardozo/OpenSetDegree.lean#L1223) | `finiteOpenDeg_displacement_bigBox` | CLOSED (0-sorry) | T408, T419, T424, T426, T429, T432, T441 |
| T444 | [1246](Cardozo/OpenSetDegree.lean#L1246) | `finiteOpenDeg_sub_const` | CLOSED (0-sorry) | T408, T427, T429, T432 |

### [Cardozo/PerturbedField.lean](Cardozo/PerturbedField.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T445 | [44](Cardozo/PerturbedField.lean#L44) | `continuous_wfSum` | CLOSED (0-sorry) | — |
| T446 | [47](Cardozo/PerturbedField.lean#L47) | `wfSum_antitone` | CLOSED (0-sorry) | — |
| T447 | [51](Cardozo/PerturbedField.lean#L51) | `exists_wfThreshold` | CLOSED (0-sorry) | T445 |
| T448 | [87](Cardozo/PerturbedField.lean#L87) | `wfSum_wfThreshold` | CLOSED (0-sorry) | T447 |
| T449 | [96](Cardozo/PerturbedField.lean#L96) | `simplexProj_variational` | CLOSED (0-sorry) | T447, T448 |
| T450 | [118](Cardozo/PerturbedField.lean#L118) | `eq_simplexProj_of_variational` | CLOSED (0-sorry) | T447, T448, T449 |
| T451 | [140](Cardozo/PerturbedField.lean#L140) | `simplexProj_pmf` | CLOSED (0-sorry) | T447, T448, T450 |
| T452 | [143](Cardozo/PerturbedField.lean#L143) | `simplexProj_sq_dist_le` | CLOSED (0-sorry) | T447, T448, T449 |
| T453 | [170](Cardozo/PerturbedField.lean#L170) | `continuous_simplexProj_pmf` | CLOSED (0-sorry) | T447, T448, T452 |
| T454 | [209](Cardozo/PerturbedField.lean#L209) | `simplexProj_add_eq_self_iff` | CLOSED (0-sorry) | T447, T448, T450 |
| T455 | [266](Cardozo/PerturbedField.lean#L266) | `simplexProj_sub_exterior` | CLOSED (0-sorry) | T447, T448, T450 |
| T456 | [303](Cardozo/PerturbedField.lean#L303) | `rowToAmb_injective` | CLOSED (0-sorry) | — |
| T457 | [309](Cardozo/PerturbedField.lean#L309) | `rowProj_rowToAmb` | CLOSED (0-sorry) | T447, T448, T451 |
| T458 | [314](Cardozo/PerturbedField.lean#L314) | `rowToAmb_mem_Icc` | CLOSED (0-sorry) | — |
| T459 | [320](Cardozo/PerturbedField.lean#L320) | `continuous_rowProj_pmf` | CLOSED (0-sorry) | T447, T448, T453 |
| T460 | [325](Cardozo/PerturbedField.lean#L325) | `continuous_rowToAmb_rowProj` | CLOSED (0-sorry) | T447, T448, T459 |
| T461 | [334](Cardozo/PerturbedField.lean#L334) | `isScoreRoot_max_eq_expect` | CLOSED (0-sorry) | — |
| T462 | [352](Cardozo/PerturbedField.lean#L352) | `ambEq_zero_iff_isScoreRoot` | CLOSED (0-sorry) | T447, T448, T454, T457 |
| T463 | [435](Cardozo/PerturbedField.lean#L435) | `errSq_nonneg` | CLOSED (0-sorry) | — |
| T464 | [441](Cardozo/PerturbedField.lean#L441) | `expect_liveTestVal` | CLOSED (0-sorry) | T029, T037 |
| T465 | [447](Cardozo/PerturbedField.lean#L447) | `expect_swTestVal` | CLOSED (0-sorry) | — |
| T466 | [469](Cardozo/PerturbedField.lean#L469) | `expect_testScore_eq_neg_errSq` | CLOSED (0-sorry) | T036, T464, T465 |
| T467 | [501](Cardozo/PerturbedField.lean#L501) | `errSq_eq_zero_iff_protectsPlayer` | CLOSED (0-sorry) | — |
| T468 | [545](Cardozo/PerturbedField.lean#L545) | `sum_testWeights_le_mul_sqrt_errSq` | CLOSED (0-sorry) | — |
| T469 | [612](Cardozo/PerturbedField.lean#L612) | `manyPenalty_nonneg` | CLOSED (0-sorry) | T021, T025 |
| T470 | [626](Cardozo/PerturbedField.lean#L626) | `manyPenalty_eq_zero_iff` | CLOSED (0-sorry) | T021, T025, T469 |
| T471 | [661](Cardozo/PerturbedField.lean#L661) | `not_isInMany_of_mem_safeLabels` | CLOSED (0-sorry) | — |
| T472 | [679](Cardozo/PerturbedField.lean#L679) | `chiScale_pos` | CLOSED (0-sorry) | T469, T470, T471 |
| T473 | [693](Cardozo/PerturbedField.lean#L693) | `chiCutoff_mem_Icc` | CLOSED (0-sorry) | — |
| T474 | [697](Cardozo/PerturbedField.lean#L697) | `chiCutoff_eq_one_of_manyPenalty_le` | CLOSED (0-sorry) | T472 |
| T475 | [705](Cardozo/PerturbedField.lean#L705) | `chiCutoff_eq_zero_of_manyPenalty_ge` | CLOSED (0-sorry) | T472 |
| T476 | [713](Cardozo/PerturbedField.lean#L713) | `manyPenalty_ge_three_chiScale_of_mem_safeLabels` | CLOSED (0-sorry) | — |
| T477 | [748](Cardozo/PerturbedField.lean#L748) | `lineTarget_supp_in_menu` | CLOSED (0-sorry) | T031 |
| T478 | [767](Cardozo/PerturbedField.lean#L767) | `lineTarget_sum_menu` | CLOSED (0-sorry) | T477 |
| T479 | [786](Cardozo/PerturbedField.lean#L786) | `menuMass_le_one` | CLOSED (0-sorry) | — |
| T480 | [793](Cardozo/PerturbedField.lean#L793) | `lineDepart_nonneg` | CLOSED (0-sorry) | T479 |
| T481 | [801](Cardozo/PerturbedField.lean#L801) | `one_le_add_lineDepart_of_ne` | CLOSED (0-sorry) | T479 |
| T482 | [847](Cardozo/PerturbedField.lean#L847) | `menuCond_sum_one` | CLOSED (0-sorry) | — |
| T483 | [911](Cardozo/PerturbedField.lean#L911) | `expect_soloScore_eq` | CLOSED (0-sorry) | — |
| T484 | [932](Cardozo/PerturbedField.lean#L932) | `expect_prelimScore_eq` | CLOSED (0-sorry) | T466, T483 |
| T485 | [942](Cardozo/PerturbedField.lean#L942) | `expect_singleLineCorr_eq_zero` | CLOSED (0-sorry) | T482 |
| T486 | [1012](Cardozo/PerturbedField.lean#L1012) | `root_max_perturbedScore_eq` | CLOSED (0-sorry) | T036, T461, T484, T485 |
| T487 | [1034](Cardozo/PerturbedField.lean#L1034) | `root_active_line_target_ineq` | CLOSED (0-sorry) | T461, T477, T478, T481, T482, T485 |
| T488 | [1160](Cardozo/PerturbedField.lean#L1160) | `continuous_productD_expect` | CLOSED (0-sorry) | — |
| T489 | [1167](Cardozo/PerturbedField.lean#L1167) | `continuous_soloRow_pmf` | CLOSED (0-sorry) | — |
| T490 | [1180](Cardozo/PerturbedField.lean#L1180) | `continuous_perturbedScore_on` | CLOSED (0-sorry) | T488, T489 |
| T491 | [1259](Cardozo/PerturbedField.lean#L1259) | `continuous_perturbedMap_on` | CLOSED (0-sorry) | T447, T448, T453, T459, T490 |
| T492 | [1272](Cardozo/PerturbedField.lean#L1272) | `continuous_perturbedMap` | CLOSED (0-sorry) | T447, T448, T491 |

### [Cardozo/PerturbedGame.lean](Cardozo/PerturbedGame.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T493 | [43](Cardozo/PerturbedGame.lean#L43) | `finset_tendsto_sum'` | CLOSED (0-sorry) | — |
| T494 | [55](Cardozo/PerturbedGame.lean#L55) | `eventually_all_finset'` | CLOSED (0-sorry) | — |
| T495 | [69](Cardozo/PerturbedGame.lean#L69) | `mem_safeLabels_cases` | CLOSED (0-sorry) | T290, T478, T480, T481 |
| T496 | [168](Cardozo/PerturbedGame.lean#L168) | `safe_inLimitingGraph_mem_safeLabels_of_not_many` | CLOSED (0-sorry) | T024, T025, T027, T030, T031, T275, T291, T292, T293, T300, T463, T473, T477, T486, T487, T493, T494, T524 |
| T497 | [549](Cardozo/PerturbedGame.lean#L549) | `safe_inLimitingGraph_protected_of_many` | CLOSED (0-sorry) | T012, T021, T023, T028, T031, T036, T037, T090, T290, T291, T292, T295, T300, T447, T448, T457, T459, T463, T467, T470, T472, T474, T480, T486, T487, T488, T489, T493, T494, T524, T525 |
| T498 | [1121](Cardozo/PerturbedGame.lean#L1121) | `safe_inLimitingGraph_mem_strictLabels` | CLOSED (0-sorry) | T091, T295, T401, T496, T497, T526 |
| T499 | [1176](Cardozo/PerturbedGame.lean#L1176) | `isOpen_ambBall` | CLOSED (0-sorry) | — |
| T500 | [1180](Cardozo/PerturbedGame.lean#L1180) | `isClosed_ambClosedBall` | CLOSED (0-sorry) | — |
| T501 | [1184](Cardozo/PerturbedGame.lean#L1184) | `isBounded_ambBall` | CLOSED (0-sorry) | T458 |
| T502 | [1197](Cardozo/PerturbedGame.lean#L1197) | `mem_ambBall_self` | CLOSED (0-sorry) | — |
| T503 | [1201](Cardozo/PerturbedGame.lean#L1201) | `ambClosedBall_subset_bigBox` | CLOSED (0-sorry) | T458 |
| T504 | [1208](Cardozo/PerturbedGame.lean#L1208) | `frontier_ambBall_subset` | CLOSED (0-sorry) | T499, T500 |
| T505 | [1230](Cardozo/PerturbedGame.lean#L1230) | `safeSepRadius_pos_and_le` | CLOSED (0-sorry) | T456 |
| T506 | [1248](Cardozo/PerturbedGame.lean#L1248) | `disjoint_ambClosedBall_of_ne` | CLOSED (0-sorry) | T505 |
| T507 | [1325](Cardozo/PerturbedGame.lean#L1325) | `isolatorHomotopyMap_zero` | CLOSED (0-sorry) | T447, T448 |
| T508 | [1331](Cardozo/PerturbedGame.lean#L1331) | `isolatorHomotopyMap_one` | CLOSED (0-sorry) | T031, T447, T448, T455 |
| T509 | [1350](Cardozo/PerturbedGame.lean#L1350) | `strictLabel_isolator_degree_one` | CLOSED (0-sorry) | T024, T025, T027, T031, T275, T290, T372, T408, T432, T439, T444, T447, T448, T453, T457, T458, T459, T461, T462, T472, T475, T476, T477, T478, T480, T481, T488, T489, T490, T495, T499, T501, T502, T504, T505, T507, T508 |

### [Cardozo/ProtectedProduct.lean](Cardozo/ProtectedProduct.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T510 | [42](Cardozo/ProtectedProduct.lean#L42) | `toSimplex_pmf` | CLOSED (0-sorry) | — |
| T511 | [47](Cardozo/ProtectedProduct.lean#L47) | `continuous_toSimplex` | CLOSED (0-sorry) | — |
| T512 | [66](Cardozo/ProtectedProduct.lean#L66) | `gainUpdate_optimal` | CLOSED (0-sorry) | — |
| T513 | [103](Cardozo/ProtectedProduct.lean#L103) | `continuous_gainUpdate` | CLOSED (0-sorry) | — |
| T514 | [118](Cardozo/ProtectedProduct.lean#L118) | `exists_stage_nash` | CLOSED (0-sorry) | T155, T510, T511, T512, T513 |
| T515 | [162](Cardozo/ProtectedProduct.lean#L162) | `exists_auxNash` | CLOSED (0-sorry) | T514 |
| T516 | [177](Cardozo/ProtectedProduct.lean#L177) | `PriceMinimum.exists_safe` | CLOSED (0-sorry) | T515 |
| T517 | [183](Cardozo/ProtectedProduct.lean#L183) | `strict_floor_no_exit` | CLOSED (0-sorry) | T017, T514 |
| T518 | [205](Cardozo/ProtectedProduct.lean#L205) | `protects_noncontroller` | CLOSED (0-sorry) | T012, T028, T029, T220, T275 |
| T519 | [243](Cardozo/ProtectedProduct.lean#L243) | `protected_at_minimum_of_no_controllers` | CLOSED (0-sorry) | T516, T518 |
| T520 | [254](Cardozo/ProtectedProduct.lean#L254) | `protected_of_controller_tests` | CLOSED (0-sorry) | T518 |
| T521 | [266](Cardozo/ProtectedProduct.lean#L266) | `slice_price_le` | CLOSED (0-sorry) | T532 |
| T522 | [316](Cardozo/ProtectedProduct.lean#L316) | `slice_min_of_no_descent` | CLOSED (0-sorry) | — |
| T523 | [354](Cardozo/ProtectedProduct.lean#L354) | `first_floor_segment` | CLOSED (0-sorry) | — |
| T524 | [404](Cardozo/ProtectedProduct.lean#L404) | `exists_line_target` | CLOSED (0-sorry) | T220 |

### [Cardozo/SafeLabels.lean](Cardozo/SafeLabels.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T525 | [34](Cardozo/SafeLabels.lean#L34) | `lineSplit_protects` | CLOSED (0-sorry) | T524 |
| T526 | [63](Cardozo/SafeLabels.lean#L63) | `safeLabels_protected` | CLOSED (0-sorry) | T012, T028, T520, T525 |

### [Cardozo/TreePrice.lean](Cardozo/TreePrice.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T527 | [29](Cardozo/TreePrice.lean#L29) | `prependRow_suffix` | CLOSED (0-sorry) | T178, T248 |
| T528 | [57](Cardozo/TreePrice.lean#L57) | `expect_stay_mul` | CLOSED (0-sorry) | T014 |
| T529 | [66](Cardozo/TreePrice.lean#L66) | `oneStepAux_linear` | CLOSED (0-sorry) | — |
| T530 | [78](Cardozo/TreePrice.lean#L78) | `prependRow_values` | CLOSED (0-sorry) | T248, T270, T527, T528 |
| T531 | [133](Cardozo/TreePrice.lean#L133) | `treeCosts_nonempty` | CLOSED (0-sorry) | — |
| T532 | [137](Cardozo/TreePrice.lean#L137) | `treePrice_le_cost` | CLOSED (0-sorry) | T246 |
| T533 | [148](Cardozo/TreePrice.lean#L148) | `TreeGap.base_lower` | CLOSED (0-sorry) | T246 |
| T534 | [167](Cardozo/TreePrice.lean#L167) | `prependRow_base` | CLOSED (0-sorry) | T022, T529, T530 |
| T535 | [179](Cardozo/TreePrice.lean#L179) | `AuxNash.penalty_le` | CLOSED (0-sorry) | T271, T272, T530 |
| T536 | [199](Cardozo/TreePrice.lean#L199) | `AuxNash.maps_box` | CLOSED (0-sorry) | T021, T022, T023, T271, T272, T273, T529 |
| T537 | [219](Cardozo/TreePrice.lean#L219) | `treePrice_leaf` | CLOSED (0-sorry) | T532 |
| T538 | [240](Cardozo/TreePrice.lean#L240) | `treePrice_descent` | CLOSED (0-sorry) | T021, T022, T246, T531, T532, T533, T534, T535, T536, T537 |
| T539 | [263](Cardozo/TreePrice.lean#L263) | `treePrice_variation` | CLOSED (0-sorry) | T531, T532 |
| T540 | [280](Cardozo/TreePrice.lean#L280) | `continuous_treePrice` | CLOSED (0-sorry) | T539 |
| T541 | [316](Cardozo/TreePrice.lean#L316) | `TreeGap.exists_priceMinimum` | CLOSED (0-sorry) | T021, T023, T529, T536, T538, T540 |
| T542 | [355](Cardozo/TreePrice.lean#L355) | `priceMinimum_of_not_vanishing` | CLOSED (0-sorry) | T541 |
| T543 | [385](Cardozo/TreePrice.lean#L385) | `firstFloor_of_minmax` | CLOSED (0-sorry) | T281 |
| T544 | [392](Cardozo/TreePrice.lean#L392) | `vanishingTreeError_of_positive_aux` | CLOSED (0-sorry) | T542 |

### [Cardozo/TwoAndThreePlayer.lean](Cardozo/TwoAndThreePlayer.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T545 | [72](Cardozo/TwoAndThreePlayer.lean#L72) | `soloRow_uniquePureRow` | CLOSED (0-sorry) | — |
| T546 | [81](Cardozo/TwoAndThreePlayer.lean#L81) | `exists_uniform_equilibrium_absorbing_card_le_one` | CLOSED (0-sorry) | T012, T027, T033, T175, T176, T545 |
| T547 | [229](Cardozo/TwoAndThreePlayer.lean#L229) | `productD_pureQuittingRow` | CLOSED (0-sorry) | — |
| T548 | [233](Cardozo/TwoAndThreePlayer.lean#L233) | `soloRow_pureQuittingRow` | CLOSED (0-sorry) | — |
| T549 | [255](Cardozo/TwoAndThreePlayer.lean#L255) | `expect_quittingMixedRow_coord` | CLOSED (0-sorry) | — |
| T550 | [266](Cardozo/TwoAndThreePlayer.lean#L266) | `quitting_exitProb_none` | CLOSED (0-sorry) | — |
| T551 | [278](Cardozo/TwoAndThreePlayer.lean#L278) | `quitting_exitReward_none` | CLOSED (0-sorry) | — |
| T552 | [318](Cardozo/TwoAndThreePlayer.lean#L318) | `quitting_stagePayoff_none` | CLOSED (0-sorry) | — |
| T553 | [337](Cardozo/TwoAndThreePlayer.lean#L337) | `quitting_allContinue_isUniformEquilibrium` | CLOSED (0-sorry) | T001, T175, T547, T548, T550, T551, T552 |
| T554 | [403](Cardozo/TwoAndThreePlayer.lean#L403) | `quitting_multiQuit_isUniformEquilibrium` | CLOSED (0-sorry) | T001, T176, T547, T548, T550, T551 |
| T555 | [465](Cardozo/TwoAndThreePlayer.lean#L465) | `quitting_singleMixer_isUniformEquilibrium` | CLOSED (0-sorry) | T001, T012, T176, T547, T549, T550, T551, T552 |
| T556 | [728](Cardozo/TwoAndThreePlayer.lean#L728) | `twoPlayer_singleQuit_isUniformEquilibrium` | CLOSED (0-sorry) | T001, T176, T547, T548, T550, T551, T552 |
| T557 | [849](Cardozo/TwoAndThreePlayer.lean#L849) | `twoPlayer_stageZeroThreat_isUniformEquilibrium` | CLOSED (0-sorry) | T001, T003, T014, T033, T156, T159, T163, T171, T174, T547, T548, T549, T550, T551, T552 |
| T558 | [1233](Cardozo/TwoAndThreePlayer.lean#L1233) | `exists_uniform_equilibrium_quitting_card_le_two` | CLOSED (0-sorry) | T001, T546, T553, T554, T555, T556, T557 |
| T559 | [1393](Cardozo/TwoAndThreePlayer.lean#L1393) | `hasPunishment_of_stationary_cap` | CLOSED (0-sorry) | T159, T162, T173 |
| T560 | [1413](Cardozo/TwoAndThreePlayer.lean#L1413) | `threePlayer_lShape_isUniformEquilibrium` | CLOSED (0-sorry) | T020, T240, T559 |
| T561 | [1466](Cardozo/TwoAndThreePlayer.lean#L1466) | `solanVieille2002_isAbsorbingGame` | CLOSED (0-sorry) | T001 |
| T562 | [1477](Cardozo/TwoAndThreePlayer.lean#L1477) | `sv_stage_phase_invariant` | CLOSED (0-sorry) | — |
| T563 | [1496](Cardozo/TwoAndThreePlayer.lean#L1496) | `sv_stage_zero_even_odd` | CLOSED (0-sorry) | T552 |
| T564 | [1567](Cardozo/TwoAndThreePlayer.lean#L1567) | `sv_stage_succ_even_odd` | CLOSED (0-sorry) | T014, T156, T550, T551, T552, T561, T562, T563 |
| T565 | [1637](Cardozo/TwoAndThreePlayer.lean#L1637) | `solanVieille2002_delivers_discounted_of_gt_regret` | CLOSED (0-sorry) | T007, T552, T561, T562, T563, T564 |

### [CardozoAbsorbing2026.lean](CardozoAbsorbing2026.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T566 | [36](CardozoAbsorbing2026.lean#L36) | `CardozoAbsorbing2026.exists_limiting_minmax` | CLOSED (0-sorry) | T368 |
| T567 | [44](CardozoAbsorbing2026.lean#L44) | `CardozoAbsorbing2026.local_label_degree_comparison` | CLOSED (0-sorry) | T202 |
| T568 | [67](CardozoAbsorbing2026.lean#L67) | `CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum` | CLOSED (0-sorry) | T012, T284, T516, T517, T526, T567 |
| T569 | [94](CardozoAbsorbing2026.lean#L94) | `CardozoAbsorbing2026.safeProductProposition_of_floor_selection` | CLOSED (0-sorry) | T542, T543 |
| T570 | [113](CardozoAbsorbing2026.lean#L113) | `CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError` | CLOSED (0-sorry) | T568, T569 |
| T571 | [125](CardozoAbsorbing2026.lean#L125) | `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite` | CLOSED (0-sorry) | T274, T546, T566, T570 |
| T572 | [138](CardozoAbsorbing2026.lean#L138) | `CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite` | CLOSED (0-sorry) | T001, T558, T571 |

### [CardozoQuittingSPE2026.lean](CardozoQuittingSPE2026.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T573 | [61](CardozoQuittingSPE2026.lean#L61) | `CardozoQuittingSPE2026.subgameDelivers_iff_update` | CLOSED (0-sorry) | — |


## Lean proof audit

The audit used `import all` on all 20 Frontier modules and ran `Lean.collectAxioms` / `#print axioms` on every constant and every named lemma and theorem (**573/573**). Zero constants depend on `sorryAx` or any axiom outside `{propext, Classical.choice, Quot.sound}`. Output is grouped by module in declaration order.
### Cardozo/AbsorbingModel.lean (34)

```text
'Uniform.Frontier.CardozoAbsorbing2026.quittingGame_isAbsorbingGame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.payoff_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_absorbingPayoff_le_payoffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stream_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.average_stream_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.discounted_stream_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_add_sum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_eq_sum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_add_exitProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_eq_zero_iff_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_exitReward_le_exitProb_mul_payoffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitReward_eq_zero_of_exitProb_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stationaryProfile_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.jointLaw_stationaryProfile_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_liveMean_le_payoffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hazard_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hazard_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_expectedExitReward_le_hazard_mul_payoffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expectedExitReward_eq_zero_of_isSafeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloScore_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloScore_anti_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_soloLiveMean_eq_liveMean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_soloHazard_eq_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_eq_zero_of_isSafeProduct_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.delivers_average_of_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibriumPayoff_extend_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eq_absorbingPayoff_of_isUniformEquilibriumPayoff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/BlockMotion.lean (57)

```text
'Uniform.Frontier.Cardozo.listVarSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finDist_expect_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finDist_expect_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.listExceedProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.listExceedProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.listFinalSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mul_listExceedProb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.listExceedProb_zero_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_productD_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.branchRow_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.branchRow_append_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.branchRow_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.branchRow_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloExpect_exit_add_stay_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.add_soloScore_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.add_soloScore_le_of_safe_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.oneStepResp_le_of_safe_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.oneStepResp_le_max_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safeLeaf_eq_prependRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safeLeaf_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safeLeaf_bestResp_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safeLeaf_bestResp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.padTree_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.TreeGap.base_lower_two_h' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.replaceSub_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.replaceSub_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.replaceSub_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mixSub_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloRow_mixSub_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloRow_mixSub_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_mixSub_eq_powerset_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_neighborReceipt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hazard_mixSub_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expectedExitReward_mixSub_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_mixSub_le_of_ne_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_soloScore_mixSub_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.motionStepScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.motionStepScale_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.wallDecrease_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.schedIncList_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.schedTree_bestResp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.schedTree_compliance_diff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.unflagged_replicate_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.unflaggedTree_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.schedBench_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.schedIncList_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.listVarSum_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.schedBench_replicate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.listVarSum_schedIncList_replicate_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lemma_motion_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lemma_motion_regular_with_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lemma_motion_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.tendsto_sum_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.tendsto_prod_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finset_prod_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lemma_limit_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.wall_descent_and_uniform_decrease' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/BrouwerDegree.lean (55)

```text
'Uniform.Frontier.Cardozo.poly_ne_zero_eventually_ne_zero_zeroPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_sign_const_zeroPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.perturb_linear_poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eval_perturb_linear_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.det_homMat_eq_det_edgeMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.homMat_mulVec_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eval_baryPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.baryPoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.perturbVec_not_in_affineHull_of_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sgnZ_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sgnZ_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexValDeg_eq_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.det_submatrix_fullHomMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.fullHomMat_mulVec_cramer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_faceValDeg_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finRotate_apply_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finRotate_apply_castSucc' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.finRotate_symm_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finRotate_symm_apply_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnNeighbor_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnNeighbor_face_vertices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnNeighbor_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.norm_perturbVec_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexValDeg_eq_zero_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_zero' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_succ' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_symm_zero' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_symm_succ' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_mul' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_one' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendZero_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sign_permExtendZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendLast_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.permExtendLast_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sign_permExtendLast' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_eq_zero_of_neg_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cellDeg_homotopy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_kuhnBary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_kuhnBary_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.homMat_kuhnPt_mulVec_kuhnBary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.det_homMat_kuhnPt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.det_homMat_kuhnPt_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.norm_canonPt_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.threshList_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.threshList_length_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_threshList_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.threshList_getElem_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.threshList_getElem_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.norm_plInterp_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.plInterp_eq_simplex_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.parentPerm_key_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.perm_eq_of_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnPt_fine_mem_coarse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnBary_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cellDeg_refine_plInterp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/CubeDegree.lean (9)

```text
'Uniform.Frontier.Cardozo.simplexValDeg_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cellDeg_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexValDeg_zero_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_degreeCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnNeighbor_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cellDeg_displacement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.degreeCells_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cube_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finite_fixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/ExitDecomposition.lean (24)

```text
'Uniform.Frontier.Cardozo.stage_succ_live_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_succ_live_update_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.average_stream_eq_cumStage_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_succ_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.centeredCum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.centeredCum_succ_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_stationary_history_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stream_stationary_succ_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stream_stationary_safe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stream_stationary_pos_hazard_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_one_sub_pow_le_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_average_stationary_sub_receipt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.discounted_stationary_live_eq_cardozo_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.centeredCum_le_of_step_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.average_update_stationary_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_slack_of_bestSoloReceiptLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_nat_threshold_of_const_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibrium_of_stationary_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibrium_of_stationary_pos_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.postHistory_eq_nil_of_length' depends on axioms: [propext]
'Uniform.Frontier.Cardozo.postHistory_cons_of_le' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.stage_update_shiftProfile_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/FirstLoss.lean (23)

```text
'Uniform.Frontier.Cardozo.global_perturbedMap_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.minComponent_not_priceDescentAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_outMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.outMap_mem_priceBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.outMap_of_isSafeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.outMap_at_inLimitingGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isCompact_limitingGraphAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sublevelComponent_clopen_open_and_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isBounded_targetOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isOpen_targetOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.disjoint_frontier_union_of_disjoint_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.ambBall_subset_ambClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.degInto_eq_of_frontier_no_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.degInto_local_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.degInto_const_on_component' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.degInto_at_minComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.strictLabels_card_pos_of_priceMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.wallDecrease_le_sInf_connectLevels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.badComps_finite_occupied' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.targetOpen_deg_decomp_isolators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.nonregular_boundary_produces_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.firstLossComparison_of_priceMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cardozo_local_label_degree_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/GeneralNPlayer.lean (79)

```text
'Uniform.Frontier.Cardozo.jointLaw_liveRowProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.condJointLaw_update_liveRowProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hasDerivAt_finset_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exp_le_one_add_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.potU_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.potU_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.potV_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mul_le_potV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.potV_step_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.liveDriftSum_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.liveDriftSum_cons_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.centeredCum_eq_liveEndDrift_add_sum_exitExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_exitExcess_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.potVEnd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mul_liveDrift_le_potVEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hasPunishment_of_hasUpperMinmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_two_guarantees_of_hasLowerMinmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_le_iidExp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_mul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_id_of_mean_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_pow4_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.iidExp_exceed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_inv_sq_Icc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.monDriftSum_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.monDriftSum_cons_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.firstAlarm_cons_of_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.firstAlarm_eq_none_iff_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.firstAlarm_append_of_some' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_update_monitoringProfile_of_alarm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.condJointLaw_update_monitoringProfile_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_mon_sub_supp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_mon_sub_stat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_supp_update_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibrium_of_safe_play' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_prodWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_soloProdWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.productD_soloRow_pmf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_safe_play_of_safeProductProposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_of_safeProductProposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treeStayProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treeStayProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treePayoff_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_treePayoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.deviator_identification_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafHistFrom_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafHistFrom_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafMass_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafMassDev_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafMassPair_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_fin_succ_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_leafMass_eq_treeStayProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_leafMassPair_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.productD_solo_mul_solo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafMassDev_mul_leafMassDev' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_le_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_mul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_purePlan_ge_behLeafExpect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_update_treePunProfile_of_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_tree_sub_treePayoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_update_tree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_of_mu_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.oneStepResp_eq_sup'_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.oneStepResp_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_oneStepResp_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.le_oneStepResp_of_hasLowerMinmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.unique_safe_reply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_rareSwitch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloRow_rareSwitch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_two_switches' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.switchPolynomial_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.switchPolynomial_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.two_controllers_harm_third_at_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/LabelTransport.lean (3)

```text
'Uniform.Frontier.Cardozo.persistent_of_firstLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.top_minComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.strict_floor_of_local_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/LimitingGraph.lean (16)

```text
'Uniform.Frontier.Cardozo.finset_tendsto_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finset_tendsto_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finset_tendsto_inf'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eventually_all_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_inLimitingGraph_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSafe_and_controller_of_lineDepart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.tendsto_productD_expect_of_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.tendsto_soloRow_pmf_of_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_testScore_and_errSq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.auxNash_of_inLimitingGraph_of_pos_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safe_limit_soloScore_le_and_owner_tie' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.prod_one_sub_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_opponent_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.binding_floor_inactive_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.binding_floor_score_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safe_limit_rates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/LimitingMinmax.lean (68)

```text
'Uniform.Frontier.Cardozo.coeff_polyTrunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.natDegree_polyTrunc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.map_polyTrunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.polyTrunc_eq_self_of_natDegree_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pseudoRemAux_coeff_zero_above' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.natDegree_pseudoRem_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pseudoRemAux_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pseudoRem_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_eq_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_eq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_eq_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_eq_of_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_neg_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signOf_const_of_no_zero_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_strictMono_of_deriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_strictAnti_of_deriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_eventually_sign_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_eventually_sign_atBot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_biInter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_polyNeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_polyZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_polyGe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_polySign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.evalParam_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.evalParam_natDegree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.evalParam_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_paramRootSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sortedRoots_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pairwise_lt_getElem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_sortedRoots_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePtsAux_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePts_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePtsAux_ge_head' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePtsAux_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePts_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePtsAux_getElem_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePts_getElem_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_samplePts_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signVec_eq_of_no_root_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_samplePt_same_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signVec_mem_signTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_real_of_mem_signTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.samplePts_even_mem_openCell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openCell_no_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_openCell_or_mem_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pairwise_lt_eq_map_of_order_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signTable_eq_of_root_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_openCell_of_deriv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.poly_openCell_of_deriv_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signTable_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.signTable_eq_of_lower_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_semialg_partition_signTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eval_evalParam_finSuccEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_eq_signSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_exists_finset_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_proj_iter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_one_eventually_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloScore_add_u_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isSemialg_upper_minmax_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_limiting_minmax' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/MultiController.lean (33)

```text
'Uniform.Frontier.Cardozo.abs_productD_expect_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_soloScore_sub_le_of_pmf_close' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pure_or_exists_pos_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eq_pure_of_pmf_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_rareSwitch_pmf_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.many_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_productD_two_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.coinVal_abs_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.coinVal_expect_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotNext_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotNext_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotNext_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotNext_hit_of_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_lotNext_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotProbInt_zero_of_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotProb_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lotteryTree_values_and_bestResp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lemma_lottery_localMin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.productD_pure_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.pure_signal_branch_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.offSupport_signal_score_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_zero_penalty_tree_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.slice_convex_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lemma_pair_localMin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sublevel_ball_subset_component' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.regular_incidence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sublevelComponent_pathConnected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.connectLevels_sInf_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.clopen_contradicts_sInf_connect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isOpen_priceDescentAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_isOpen_inter_strictRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_closure_strictRegion_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.multiController_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/OpenSetDegree.lean (43)

```text
'Uniform.Frontier.Cardozo.basePt_mem_cubeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.kuhnPt_mem_cubeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.norm_sub_le_of_mem_cubeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.dist_le_of_mem_cubeSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cubeSet_fine_subset_parent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_refineCells_iff_parentCube' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finite_cubes_subset_of_isBounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_openCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.refineCells_openCells_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_ball_subset_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.prism_face_spatial_mem_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.prism_face_time_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cellDeg_openCells_stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_eq_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_eq_zero_of_no_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_excision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_union_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_congr_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_biUnion_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexValDeg_zero_of_pos_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isOpen_bigOpenBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isBounded_bigOpenBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_bigOpenBox_of_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_displacement_bigBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.openDeg_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finToPiHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finToPiHomeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.norm_finToPiHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.dist_finToPiHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isBounded_preimage_finToPi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.symm_zero_iff_finToPi' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_eq_zero_of_no_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_excision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_congr_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_union_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_biUnion_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isOpen_finiteBigOpenBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isBounded_finiteBigOpenBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_finiteBigOpenBox_of_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_displacement_bigBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.finiteOpenDeg_sub_const' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/PerturbedField.lean (48)

```text
'Uniform.Frontier.Cardozo.continuous_wfSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.wfSum_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_wfThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.wfSum_wfThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexProj_variational' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eq_simplexProj_of_variational' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexProj_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexProj_sq_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_simplexProj_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexProj_add_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.simplexProj_sub_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.rowToAmb_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.rowProj_rowToAmb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.rowToAmb_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_rowProj_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_rowToAmb_rowProj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isScoreRoot_max_eq_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.ambEq_zero_iff_isScoreRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.errSq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_liveTestVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_swTestVal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_testScore_eq_neg_errSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.errSq_eq_zero_iff_protectsPlayer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_testWeights_le_mul_sqrt_errSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.manyPenalty_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.manyPenalty_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.not_isInMany_of_mem_safeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.chiScale_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.chiCutoff_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.chiCutoff_eq_one_of_manyPenalty_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.chiCutoff_eq_zero_of_manyPenalty_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.manyPenalty_ge_three_chiScale_of_mem_safeLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lineTarget_supp_in_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lineTarget_sum_menu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.menuMass_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.lineDepart_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.one_le_add_lineDepart_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.menuCond_sum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_soloScore_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_prelimScore_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_singleLineCorr_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.root_max_perturbedScore_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.root_active_line_target_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_productD_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_soloRow_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_perturbedScore_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_perturbedMap_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_perturbedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/PerturbedGame.lean (17)

```text
'Uniform.Frontier.Cardozo.finset_tendsto_sum'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eventually_all_finset'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_safeLabels_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safe_inLimitingGraph_mem_safeLabels_of_not_many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safe_inLimitingGraph_protected_of_many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safe_inLimitingGraph_mem_strictLabels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isOpen_ambBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isClosed_ambClosedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isBounded_ambBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mem_ambBall_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.ambClosedBall_subset_bigBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.frontier_ambBall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safeSepRadius_pos_and_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.disjoint_ambClosedBall_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isolatorHomotopyMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isolatorHomotopyMap_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.strictLabel_isolator_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/ProtectedProduct.lean (15)

```text
'Uniform.Frontier.Cardozo.toSimplex_pmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_toSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.gainUpdate_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_gainUpdate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_stage_nash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_auxNash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.PriceMinimum.exists_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.strict_floor_no_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.protects_noncontroller' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.protected_at_minimum_of_no_controllers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.protected_of_controller_tests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.slice_price_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.slice_min_of_no_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.first_floor_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_line_target' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/SafeLabels.lean (2)

```text
'Uniform.Frontier.Cardozo.lineSplit_protects' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.safeLabels_protected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/TreePrice.lean (18)

```text
'Uniform.Frontier.Cardozo.prependRow_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_stay_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.oneStepAux_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.prependRow_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treeCosts_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treePrice_le_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.TreeGap.base_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.prependRow_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.AuxNash.penalty_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.AuxNash.maps_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treePrice_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treePrice_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.treePrice_variation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.continuous_treePrice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.TreeGap.exists_priceMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.priceMinimum_of_not_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.firstFloor_of_minmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.vanishingTreeError_of_positive_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Cardozo/TwoAndThreePlayer.lean (21)

```text
'Uniform.Frontier.Cardozo.soloRow_uniquePureRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_absorbing_card_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.productD_pureQuittingRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloRow_pureQuittingRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_quittingMixedRow_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_exitProb_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_exitReward_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_stagePayoff_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_allContinue_isUniformEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_multiQuit_isUniformEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_singleMixer_isUniformEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.twoPlayer_singleQuit_isUniformEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.twoPlayer_stageZeroThreat_isUniformEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_quitting_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hasPunishment_of_stationary_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.threePlayer_lShape_isUniformEquilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.solanVieille2002_isAbsorbingGame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sv_stage_phase_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sv_stage_zero_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sv_stage_succ_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### CardozoAbsorbing2026.lean (7)

```text
'Uniform.Frontier.CardozoAbsorbing2026.exists_limiting_minmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.local_label_degree_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.safeProductProposition_of_floor_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### CardozoQuittingSPE2026.lean (1)

```text
'Uniform.Frontier.CardozoQuittingSPE2026.subgameDelivers_iff_update' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Repository gates

### `cd lean && lake build`

Exit 0

``text
Build completed successfully (3812 jobs).
``

### `bash scripts/check_examples_gates.sh`

Exit 0 using Git Bash at repository root.

``text
=== Gate 1: Forbidden proof-escape scan in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/ ===
PASS: zero sorry/admit/native_decide/ofReduceBool in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/
=== Gate 2: Uniform/Frontier/ isolation from root library and default build ===
PASS: Uniform/Frontier/ is unimported by root library and default build target
=== Gate 3: Frontier stub marker & single-file sorry allowance ===
PASS: sorry stub confined strictly to UNPROVED CardozoAbsorbing2026.lean
=== Gate 4: Compile UniformTest/ExamplesAudit.lean and audit #print axioms ===
'Uniform.Examples.FearonPreventiveWar.isSPE_iff_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.peacefulProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.stage_war0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.stage_war1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_sum_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_eq_one_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_attackDecliner_peace0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.subgamePayoff_attackRiser_peace1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.decliner_peace1_ceiling_of_SPE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.no_peaceful_SPE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_warPayoff_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_peace_pareto_dominates_war' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_no_peaceful_SPE_of_lt_four_sevenths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.FearonPreventiveWar.witness_fearon_paradox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.SchellingEscalation.isDiscountedNash_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.periodTwoTest_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.escalationProfile_stream_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.escalationProfile_discounted_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.bellmanTable_defender_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.bellmanTable_challenger_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.testProfile_stream_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.testProfile_discounted_crisis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.escalation_equilibrium_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.witness_deterrence_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.witness_defender_credible_against_test_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.SchellingEscalation.witness_schelling_credibility_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoPayoff_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.majorityPayoff_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.counterAlloc_beats' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.no_pure_nash_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.expect_blottoEqDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.blottoPayoff_against_eq_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.majorityPayoff_against_eq_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.support_payoff_against_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoMixedGame_eq_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.blottoMixedGame_update_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoMixedGame_isNash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.Blotto3Front.blottoRepeatedProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoRepeatedGame_delivers_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.Blotto3Front.blottoRepeatedGame_isUniformEquilibriumPayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.isDiscountedNash_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.rubinstein_unique_spe_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.outside_option_binds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_binding_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.stationaryBargainProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.nonBinding_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.binding_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_nonBinding_isNash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_binding_isNash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.RubinsteinSanctions.witness_rubinstein_sanctions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.isSPE_iff_update' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.AllianceDeterrence.stationaryAllianceProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.natoProfile_subgamePayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.ally_abandon_subgamePayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.natoValue_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.nato_credible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.AllianceDeterrence.collapseProfile_subgamePayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.collapseValue_bellman_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.cheapTalkCollapseProfile_isSPE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.witness_nato_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.AllianceDeterrence.witness_alliance_deterrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.isDiscountedNash_iff_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.grimTriggerProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.grimTrigger_discounted_coop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.oneShotDefect_discounted_coop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.coopBellmanTable_superharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.grimTrigger_equilibrium_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.witness_patience_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.witness_beta_threshold_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.TariffWarMonitoring.witness_tariff_monitoring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.expect_strongEqDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.expect_weakEqDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.weak_cap_le_seven_sixths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.strong_guarantee_ge_seven_sixths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_update_le_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_eq_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymMixedGame_isNash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.no_pure_nash_equilibrium' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedProfile_phase_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_delivers_average' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Examples.BlottoAsymmetric.blottoAsymRepeatedGame_isUniformEquilibriumPayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'UniformTest.ExamplesAudit.mixed_row_timing_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.mixed_row_timing_pin_one_third' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.schelling_mixed_row_timing_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.alliance_mixed_row_timing_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformTest.ExamplesAudit.alliance_mixed_row_timing_pin_one_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
PASS: 87 audited theorems satisfy #print axioms <= {propext, Classical.choice, Quot.sound}
ALL EXAMPLES GATES PASSED
``