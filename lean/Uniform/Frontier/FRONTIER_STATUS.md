# Cardozo frontier handoff

**UNPROVED** · 2026-12-26 · Lean 4.36.0 · baseline `03c6fee`

Of 304 named lemmas and theorems, **300 are closed**. One proof has a placeholder and 3 further declarations depend on it. The default library and examples remain isolated. Passing the default build does not certify the Frontier.

## What is proved

* All absorbing games with at most one player and all binary quitting games with at most two players. General two-player absorbing games with arbitrary finite actions still lack an unconditional proof here.
* The three-player L-shaped sufficient conditions allow either individual switch to be profitable in live play. Against that switch the other controller can cap the deviator's payoff. The proof uses initial-history incentives and does not require continuation equilibria. There are also all-continue, multi-quitter and single-mixer criteria for arbitrary player counts.
* The four-player Solan–Vieille check supplies discounted delivery across all states for ε > 128/6475. It makes no claim for arbitrarily small ε.
* The semialgebraic proof of limiting minmax now supplies the original interface. The finite-tree argument proves descent by at least 2h times the hazard and excludes positive hazard at any auxiliary Nash equilibrium at a price minimum. It does not itself construct a Nash equilibrium.
* The two-controller first-floor argument in [Cardozo §4.2](https://arxiv.org/pdf/2612.27766v1#page=12) is proved in `two_controllers_harm_third_at_floor`. Independent switches produce a quadratic loss for a sole safe reply. All other replies stay strictly negative near the baseline, contradicting the lower minmax bound. The conclusion is that the harmed player is also a controller.
* The independent degree module proves finite-mesh homotopy with zero lateral contributions and subdivision for the interpolant. A degree on open sets with normalization and excision remains to be developed.

## Isolation and workspace

The literal escape sweep was clean in all eight Lean files. The only proof placeholder is in the isolated top-level Frontier file. No root import or companion stub was added.

The checkout started clean at `03c6fee`. A concurrent process created `62736bc` and `6f2f8da` during the work. The local tracking reflog recorded `62736bc update by push`. No commit, push or PR was requested from this session. Compare against `03c6fee` as well as checking the index, working tree and untracked files. All observed source changes are within `lean/Uniform/Frontier/`.

## Open statements

Only the first declaration below contains a literal `sorry`. The others have proof terms but use it transitively. The complete Lean signatures are reproduced from the source.

### T300 · `exists_strict_floor_of_priceMinimum`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:47](CardozoAbsorbing2026.lean#L47) · proof hole on line 57

```lean
theorem exists_strict_floor_of_priceMinimum
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (_hl : HasLimitingMinmax G s₀ ℓ)
    (h W : ℝ) (D : I → ℝ) (_hh : 0 < h) (_hsmall : h < 1 / 8)
    (_gap : TreeGap G s₀ ℓ (2 * h)) (_hm : PriceMinimum G s₀ ℓ h W D)
    (_hf : FirstFloor G s₀ ℓ h) :
    ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)
```

At one small scale, construct a protected safe row strict at the lower corner of the continuation box. The no-exit case needs live-game mixed Nash existence, and the positive-hazard case needs short-block price descent, the coordinate-slice comparison and nonregular-point exclusion, then the perturbed equilibrium count and its transport across price components in [Cardozo §§3–8](https://arxiv.org/pdf/2612.27766v1).

### T302 · `exists_safeProductProposition_of_not_vanishingTreeError`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:79](CardozoAbsorbing2026.lean#L79) · inherited

```lean
theorem exists_safeProductProposition_of_not_vanishingTreeError
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (hp : ¬ HasVanishingTreeError G s₀ ℓ) :
    SafeProductProposition G s₀ ℓ
```

The scale reduction is proved in `safeProductProposition_of_floor_selection`. Instantiating it requires the open selection statement at each sufficiently small scale.

### T303 · `exists_uniform_equilibrium_absorbing_finite`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:91](CardozoAbsorbing2026.lean#L91) · inherited

```lean
theorem exists_uniform_equilibrium_absorbing_finite
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v
```

The positive-error branch uses the open safe product implication. The limiting minmax vector and the vanishing-error branch are proved independently.

### T304 · `exists_uniform_equilibrium_quitting_finite`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:103](CardozoAbsorbing2026.lean#L103) · inherited

```lean
theorem exists_uniform_equilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v
```

For more than two players this corollary invokes the open general absorbing-game theorem. The direct binary quitting result for at most two players is independent.

## Independent checks

Each command ran from `lean/`. The warning count is for direct Lean invocation. Building named Frontier modules with Lake also enables style linters and prints additional warnings in the degree and minmax files.

| Command | Exit | Warnings | Errors |
|---|---:|---:|---:|
| `lake env lean Uniform/Frontier/Cardozo/AbsorbingModel.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/BrouwerDegree.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/ExitDecomposition.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/GeneralNPlayer.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/LimitingMinmax.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/TreePrice.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/TwoAndThreePlayer.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/CardozoAbsorbing2026.lean` | 0 | 1 | 0 |

## Dependency DAG

Each row lists the IDs of its Frontier prerequisites. A dash means no named Frontier proof is needed. The graph has 611 edges. The audit follows the constants in Lean's elaborated proof terms and types, traverses generated auxiliaries and definitions to the next named lemma or theorem, and checks acyclicity. It includes private lemmas. Source lines refer to this snapshot.

### [Cardozo/AbsorbingModel.lean](Cardozo/AbsorbingModel.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T001 | [62](Cardozo/AbsorbingModel.lean#L62) | `CardozoAbsorbing2026.quittingGame_isAbsorbingGame` | CLOSED (0-sorry) | — |
| T002 | [102](Cardozo/AbsorbingModel.lean#L102) | `payoff_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | — |
| T003 | [110](Cardozo/AbsorbingModel.lean#L110) | `abs_absorbingPayoff_le_payoffBound` | CLOSED (0-sorry) | — |
| T004 | [117](Cardozo/AbsorbingModel.lean#L117) | `stage_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T002 |
| T005 | [139](Cardozo/AbsorbingModel.lean#L139) | `stream_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T004 |
| T006 | [147](Cardozo/AbsorbingModel.lean#L147) | `average_stream_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T005 |
| T007 | [158](Cardozo/AbsorbingModel.lean#L158) | `discounted_stream_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T005 |
| T008 | [184](Cardozo/AbsorbingModel.lean#L184) | `stayProb_nonneg` | CLOSED (0-sorry) | — |
| T009 | [190](Cardozo/AbsorbingModel.lean#L190) | `stayProb_add_sum_erase` | CLOSED (0-sorry) | — |
| T010 | [198](Cardozo/AbsorbingModel.lean#L198) | `exitProb_eq_sum_erase` | CLOSED (0-sorry) | T009 |
| T011 | [206](Cardozo/AbsorbingModel.lean#L206) | `stayProb_le_one` | CLOSED (0-sorry) | T009 |
| T012 | [215](Cardozo/AbsorbingModel.lean#L215) | `exitProb_nonneg` | CLOSED (0-sorry) | T010 |
| T013 | [222](Cardozo/AbsorbingModel.lean#L222) | `exitProb_le_one` | CLOSED (0-sorry) | T008 |
| T014 | [230](Cardozo/AbsorbingModel.lean#L230) | `stayProb_add_exitProb` | CLOSED (0-sorry) | — |
| T015 | [237](Cardozo/AbsorbingModel.lean#L237) | `exitProb_eq_zero_iff_pure` | CLOSED (0-sorry) | T010, T009 |
| T016 | [266](Cardozo/AbsorbingModel.lean#L266) | `abs_exitReward_le_exitProb_mul_payoffBound` | CLOSED (0-sorry) | T003, T010 |
| T017 | [281](Cardozo/AbsorbingModel.lean#L281) | `exitReward_eq_zero_of_exitProb_eq_zero` | CLOSED (0-sorry) | T016 |
| T018 | [305](Cardozo/AbsorbingModel.lean#L305) | `stationaryProfile_live` | CLOSED (0-sorry) | — |
| T019 | [313](Cardozo/AbsorbingModel.lean#L313) | `jointLaw_stationaryProfile_live` | CLOSED (0-sorry) | T018 |
| T020 | [399](Cardozo/AbsorbingModel.lean#L399) | `abs_liveMean_le_payoffBound` | CLOSED (0-sorry) | — |
| T021 | [404](Cardozo/AbsorbingModel.lean#L404) | `hazard_nonneg` | CLOSED (0-sorry) | T012 |
| T022 | [411](Cardozo/AbsorbingModel.lean#L411) | `hazard_le_one` | CLOSED (0-sorry) | T013 |
| T023 | [416](Cardozo/AbsorbingModel.lean#L416) | `abs_expectedExitReward_le_hazard_mul_payoffBound` | CLOSED (0-sorry) | T016 |
| T024 | [434](Cardozo/AbsorbingModel.lean#L434) | `expectedExitReward_eq_zero_of_isSafeProduct` | CLOSED (0-sorry) | T023 |
| T025 | [442](Cardozo/AbsorbingModel.lean#L442) | `soloHazard_nonneg` | CLOSED (0-sorry) | T021 |
| T026 | [448](Cardozo/AbsorbingModel.lean#L448) | `soloHazard_le_one` | CLOSED (0-sorry) | T022 |
| T027 | [453](Cardozo/AbsorbingModel.lean#L453) | `soloScore_eq_sub` | CLOSED (0-sorry) | — |
| T028 | [466](Cardozo/AbsorbingModel.lean#L466) | `soloScore_anti_z` | CLOSED (0-sorry) | T025, T027 |
| T029 | [477](Cardozo/AbsorbingModel.lean#L477) | `expect_soloLiveMean_eq_liveMean` | CLOSED (0-sorry) | — |
| T030 | [486](Cardozo/AbsorbingModel.lean#L486) | `expect_soloHazard_eq_hazard` | CLOSED (0-sorry) | — |
| T031 | [494](Cardozo/AbsorbingModel.lean#L494) | `soloHazard_eq_zero_of_isSafeProduct_of_pos` | CLOSED (0-sorry) | T030, T025 |
| T032 | [526](Cardozo/AbsorbingModel.lean#L526) | `delivers_average_of_live` | CLOSED (0-sorry) | T006 |
| T033 | [552](Cardozo/AbsorbingModel.lean#L552) | `isUniformEquilibriumPayoff_extend_iff` | CLOSED (0-sorry) | T032 |
| T034 | [573](Cardozo/AbsorbingModel.lean#L573) | `eq_absorbingPayoff_of_isUniformEquilibriumPayoff` | CLOSED (0-sorry) | T006 |

### [Cardozo/BrouwerDegree.lean](Cardozo/BrouwerDegree.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T035 | [53](Cardozo/BrouwerDegree.lean#L53) | `poly_ne_zero_eventually_ne_zero_zeroPlus` | CLOSED (0-sorry) | — |
| T036 | [69](Cardozo/BrouwerDegree.lean#L69) | `poly_sign_const_zeroPlus` | CLOSED (0-sorry) | T035 |
| T037 | [103](Cardozo/BrouwerDegree.lean#L103) | `perturb_linear_poly_ne_zero` | CLOSED (0-sorry) | — |
| T038 | [120](Cardozo/BrouwerDegree.lean#L120) | `eval_perturb_linear_poly` | CLOSED (0-sorry) | — |
| T039 | [140](Cardozo/BrouwerDegree.lean#L140) | `det_homMat_eq_det_edgeMat` | CLOSED (0-sorry) | — |
| T040 | [203](Cardozo/BrouwerDegree.lean#L203) | `homMat_mulVec_eq_iff` | CLOSED (0-sorry) | — |
| T041 | [228](Cardozo/BrouwerDegree.lean#L228) | `eval_baryPoly` | CLOSED (0-sorry) | T038 |
| T042 | [237](Cardozo/BrouwerDegree.lean#L237) | `baryPoly_ne_zero` | CLOSED (0-sorry) | T037 |
| T043 | [278](Cardozo/BrouwerDegree.lean#L278) | `perturbVec_not_in_affineHull_of_det_zero` | CLOSED (0-sorry) | T038, T037, T035 |
| T044 | [320](Cardozo/BrouwerDegree.lean#L320) | `sgnZ_neg` | CLOSED (0-sorry) | — |
| T045 | [324](Cardozo/BrouwerDegree.lean#L324) | `sgnZ_mul` | CLOSED (0-sorry) | — |
| T046 | [352](Cardozo/BrouwerDegree.lean#L352) | `simplexValDeg_eq_eventually` | CLOSED (0-sorry) | T042, T041, T043, T036 |
| T047 | [435](Cardozo/BrouwerDegree.lean#L435) | `det_submatrix_fullHomMat` | CLOSED (0-sorry) | — |
| T048 | [475](Cardozo/BrouwerDegree.lean#L475) | `fullHomMat_mulVec_cramer` | CLOSED (0-sorry) | T047 |
| T049 | [497](Cardozo/BrouwerDegree.lean#L497) | `sum_faceValDeg_eq_zero` | CLOSED (0-sorry) | T047, T048, T040, T045, T046 |
| T050 | [837](Cardozo/BrouwerDegree.lean#L837) | `finRotate_apply_last` | CLOSED (0-sorry) | — |
| T051 | [840](Cardozo/BrouwerDegree.lean#L840) | `finRotate_apply_castSucc` | CLOSED (0-sorry) | — |
| T052 | [844](Cardozo/BrouwerDegree.lean#L844) | `finRotate_symm_apply_zero` | CLOSED (0-sorry) | T050 |
| T053 | [848](Cardozo/BrouwerDegree.lean#L848) | `finRotate_symm_apply_succ` | CLOSED (0-sorry) | T051 |
| T054 | [854](Cardozo/BrouwerDegree.lean#L854) | `kuhnNeighbor_involutive` | CLOSED (0-sorry) | T050, T052 |
| T055 | [894](Cardozo/BrouwerDegree.lean#L894) | `kuhnNeighbor_face_vertices` | CLOSED (0-sorry) | T051, T050, T053, T052 |
| T056 | [958](Cardozo/BrouwerDegree.lean#L958) | `kuhnNeighbor_sign` | CLOSED (0-sorry) | — |
| T057 | [996](Cardozo/BrouwerDegree.lean#L996) | `norm_perturbVec_le` | CLOSED (0-sorry) | — |
| T058 | [1007](Cardozo/BrouwerDegree.lean#L1007) | `simplexValDeg_eq_zero_of_ball` | CLOSED (0-sorry) | T040, T057, T046 |
| T059 | [1066](Cardozo/BrouwerDegree.lean#L1066) | `permExtendZero_zero` | CLOSED (0-sorry) | — |
| T060 | [1068](Cardozo/BrouwerDegree.lean#L1068) | `permExtendZero_succ` | CLOSED (0-sorry) | — |
| T061 | [1071](Cardozo/BrouwerDegree.lean#L1071) | `permExtendZero_symm_zero` | CLOSED (0-sorry) | — |
| T062 | [1074](Cardozo/BrouwerDegree.lean#L1074) | `permExtendZero_symm_succ` | CLOSED (0-sorry) | — |
| T063 | [1077](Cardozo/BrouwerDegree.lean#L1077) | `permExtendZero_mul` | CLOSED (0-sorry) | — |
| T064 | [1082](Cardozo/BrouwerDegree.lean#L1082) | `permExtendZero_one` | CLOSED (0-sorry) | — |
| T065 | [1086](Cardozo/BrouwerDegree.lean#L1086) | `permExtendZero_swap` | CLOSED (0-sorry) | — |
| T066 | [1102](Cardozo/BrouwerDegree.lean#L1102) | `sign_permExtendZero` | CLOSED (0-sorry) | T063, T064, T065 |
| T067 | [1115](Cardozo/BrouwerDegree.lean#L1115) | `permExtendLast_last` | CLOSED (0-sorry) | — |
| T068 | [1119](Cardozo/BrouwerDegree.lean#L1119) | `permExtendLast_castSucc` | CLOSED (0-sorry) | — |
| T069 | [1123](Cardozo/BrouwerDegree.lean#L1123) | `sign_permExtendLast` | CLOSED (0-sorry) | T066 |
| T070 | [1130](Cardozo/BrouwerDegree.lean#L1130) | `sum_eq_zero_of_neg_involution` | CLOSED (0-sorry) | — |
| T071 | [1153](Cardozo/BrouwerDegree.lean#L1153) | `cellDeg_homotopy_eq` | CLOSED (0-sorry) | T052, T055, T054, T056, T068, T067, T069, T066, T070, T049 |
| T072 | [1520](Cardozo/BrouwerDegree.lean#L1520) | `sum_kuhnBary` | CLOSED (0-sorry) | — |
| T073 | [1529](Cardozo/BrouwerDegree.lean#L1529) | `sum_kuhnBary_gt` | CLOSED (0-sorry) | — |
| T074 | [1566](Cardozo/BrouwerDegree.lean#L1566) | `homMat_kuhnPt_mulVec_kuhnBary` | CLOSED (0-sorry) | T040, T072, T073 |
| T075 | [1585](Cardozo/BrouwerDegree.lean#L1585) | `det_homMat_kuhnPt` | CLOSED (0-sorry) | T039 |
| T076 | [1633](Cardozo/BrouwerDegree.lean#L1633) | `det_homMat_kuhnPt_ne_zero` | CLOSED (0-sorry) | T075 |
| T077 | [1651](Cardozo/BrouwerDegree.lean#L1651) | `norm_canonPt_sub_le` | CLOSED (0-sorry) | — |
| T078 | [1682](Cardozo/BrouwerDegree.lean#L1682) | `threshList_pairwise` | CLOSED (0-sorry) | — |
| T079 | [1686](Cardozo/BrouwerDegree.lean#L1686) | `threshList_length_ge_two` | CLOSED (0-sorry) | — |
| T080 | [1698](Cardozo/BrouwerDegree.lean#L1698) | `mem_threshList_bounds` | CLOSED (0-sorry) | — |
| T081 | [1708](Cardozo/BrouwerDegree.lean#L1708) | `threshList_getElem_zero` | CLOSED (0-sorry) | T080, T079, T078 |
| T082 | [1721](Cardozo/BrouwerDegree.lean#L1721) | `threshList_getElem_last` | CLOSED (0-sorry) | T080, T079, T078 |
| T083 | [1747](Cardozo/BrouwerDegree.lean#L1747) | `norm_plInterp_sub_le` | CLOSED (0-sorry) | T077, T082, T081, T079, T078 |
| T084 | [1810](Cardozo/BrouwerDegree.lean#L1810) | `plInterp_eq_simplex_affine` | CLOSED (0-sorry) | T080, T079, T078 |
| T085 | [2108](Cardozo/BrouwerDegree.lean#L2108) | `parentPerm_key_lt` | CLOSED (0-sorry) | — |
| T086 | [2147](Cardozo/BrouwerDegree.lean#L2147) | `perm_eq_of_strictAnti` | CLOSED (0-sorry) | — |
| T087 | [2190](Cardozo/BrouwerDegree.lean#L2190) | `kuhnPt_fine_mem_coarse` | CLOSED (0-sorry) | T085 |
| T088 | [2248](Cardozo/BrouwerDegree.lean#L2248) | `cellDeg_refine_plInterp` | CLOSED (0-sorry) | T075, T076, T038, T074, T040, T087, T085, T086, T037, T084, T035, T045, T046, T072, T079 |

### [Cardozo/ExitDecomposition.lean](Cardozo/ExitDecomposition.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T089 | [59](Cardozo/ExitDecomposition.lean#L59) | `stage_succ_live_eq` | CLOSED (0-sorry) | T004 |
| T090 | [83](Cardozo/ExitDecomposition.lean#L83) | `stage_succ_live_update_eq` | CLOSED (0-sorry) | T089 |
| T091 | [101](Cardozo/ExitDecomposition.lean#L101) | `cumStage_zero` | CLOSED (0-sorry) | — |
| T092 | [107](Cardozo/ExitDecomposition.lean#L107) | `average_stream_eq_cumStage_div` | CLOSED (0-sorry) | — |
| T093 | [112](Cardozo/ExitDecomposition.lean#L112) | `cumStage_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T004 |
| T094 | [122](Cardozo/ExitDecomposition.lean#L122) | `cumStage_succ_live` | CLOSED (0-sorry) | T089 |
| T095 | [154](Cardozo/ExitDecomposition.lean#L154) | `centeredCum_zero` | CLOSED (0-sorry) | T091 |
| T096 | [160](Cardozo/ExitDecomposition.lean#L160) | `centeredCum_succ_live` | CLOSED (0-sorry) | T094, T014 |
| T097 | [192](Cardozo/ExitDecomposition.lean#L192) | `stage_stationary_history_indep` | CLOSED (0-sorry) | — |
| T098 | [217](Cardozo/ExitDecomposition.lean#L217) | `stream_stationary_succ_live` | CLOSED (0-sorry) | T019, T097, T089 |
| T099 | [245](Cardozo/ExitDecomposition.lean#L245) | `stream_stationary_safe_eq` | CLOSED (0-sorry) | T024, T019, T098 |
| T100 | [260](Cardozo/ExitDecomposition.lean#L260) | `stream_stationary_pos_hazard_eq` | CLOSED (0-sorry) | T019, T098 |
| T101 | [280](Cardozo/ExitDecomposition.lean#L280) | `sum_one_sub_pow_le_inv` | CLOSED (0-sorry) | — |
| T102 | [295](Cardozo/ExitDecomposition.lean#L295) | `abs_average_stationary_sub_receipt_le` | CLOSED (0-sorry) | T023, T020, T022, T100, T101 |
| T103 | [357](Cardozo/ExitDecomposition.lean#L357) | `discounted_stationary_live_eq_cardozo_ratio` | CLOSED (0-sorry) | T021, T019, T098 |
| T104 | [433](Cardozo/ExitDecomposition.lean#L433) | `centeredCum_le_of_step_potential` | CLOSED (0-sorry) | T096, T095, T008 |
| T105 | [467](Cardozo/ExitDecomposition.lean#L467) | `average_update_stationary_le` | CLOSED (0-sorry) | T092, T104, T018, T014 |
| T106 | [545](Cardozo/ExitDecomposition.lean#L545) | `exists_slack_of_bestSoloReceiptLe` | CLOSED (0-sorry) | T023, T020, T105, T025, T027 |
| T107 | [624](Cardozo/ExitDecomposition.lean#L624) | `exists_nat_threshold_of_const_div` | CLOSED (0-sorry) | — |
| T108 | [646](Cardozo/ExitDecomposition.lean#L646) | `isUniformEquilibrium_of_stationary_safe` | CLOSED (0-sorry) | T020, T107, T106, T033, T099 |
| T109 | [683](Cardozo/ExitDecomposition.lean#L683) | `isUniformEquilibrium_of_stationary_pos_hazard` | CLOSED (0-sorry) | T102, T023, T107, T106, T033 |
| T110 | [747](Cardozo/ExitDecomposition.lean#L747) | `postHistory_eq_nil_of_length` | CLOSED (0-sorry) | — |
| T111 | [755](Cardozo/ExitDecomposition.lean#L755) | `postHistory_cons_of_le` | CLOSED (0-sorry) | — |
| T112 | [773](Cardozo/ExitDecomposition.lean#L773) | `stage_update_shiftProfile_eq` | CLOSED (0-sorry) | T111, T110 |

### [Cardozo/GeneralNPlayer.lean](Cardozo/GeneralNPlayer.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T113 | [74](Cardozo/GeneralNPlayer.lean#L74) | `jointLaw_liveRowProfile` | CLOSED (0-sorry) | — |
| T114 | [83](Cardozo/GeneralNPlayer.lean#L83) | `condJointLaw_update_liveRowProfile` | CLOSED (0-sorry) | — |
| T115 | [98](Cardozo/GeneralNPlayer.lean#L98) | `abs_cumStage_le` | CLOSED (0-sorry) | — |
| T116 | [108](Cardozo/GeneralNPlayer.lean#L108) | `hasDerivAt_finset_prod` | CLOSED (0-sorry) | — |
| T117 | [175](Cardozo/GeneralNPlayer.lean#L175) | `exp_le_one_add_add_sq` | CLOSED (0-sorry) | — |
| T118 | [196](Cardozo/GeneralNPlayer.lean#L196) | `potU_pos` | CLOSED (0-sorry) | — |
| T119 | [199](Cardozo/GeneralNPlayer.lean#L199) | `potU_le` | CLOSED (0-sorry) | — |
| T120 | [205](Cardozo/GeneralNPlayer.lean#L205) | `potV_nonneg` | CLOSED (0-sorry) | — |
| T121 | [212](Cardozo/GeneralNPlayer.lean#L212) | `mul_le_potV` | CLOSED (0-sorry) | — |
| T122 | [225](Cardozo/GeneralNPlayer.lean#L225) | `potV_step_le` | CLOSED (0-sorry) | T117 |
| T123 | [351](Cardozo/GeneralNPlayer.lean#L351) | `liveDriftSum_nil` | CLOSED (0-sorry) | — |
| T124 | [355](Cardozo/GeneralNPlayer.lean#L355) | `liveDriftSum_cons_self` | CLOSED (0-sorry) | — |
| T125 | [390](Cardozo/GeneralNPlayer.lean#L390) | `centeredCum_eq_liveEndDrift_add_sum_exitExcess` | CLOSED (0-sorry) | T096, T091 |
| T126 | [433](Cardozo/GeneralNPlayer.lean#L433) | `abs_exitExcess_le` | CLOSED (0-sorry) | T016, T012, T014, T008 |
| T127 | [465](Cardozo/GeneralNPlayer.lean#L465) | `potVEnd_nonneg` | CLOSED (0-sorry) | T012, T120, T008 |
| T128 | [476](Cardozo/GeneralNPlayer.lean#L476) | `mul_liveDrift_le_potVEnd` | CLOSED (0-sorry) | T012, T124, T121, T014, T008 |
| T129 | [524](Cardozo/GeneralNPlayer.lean#L524) | `hasPunishment_of_hasUpperMinmax` | CLOSED (0-sorry) | T126, T125, T114, T124, T128, T119, T118, T127, T122, T014, T008 |
| T130 | [738](Cardozo/GeneralNPlayer.lean#L738) | `exists_two_guarantees_of_hasLowerMinmax` | CLOSED (0-sorry) | T023, T116, T022, T031, T026, T025, T027 |
| T131 | [1428](Cardozo/GeneralNPlayer.lean#L1428) | `iidExp_le_iidExp` | CLOSED (0-sorry) | — |
| T132 | [1434](Cardozo/GeneralNPlayer.lean#L1434) | `iidExp_const` | CLOSED (0-sorry) | — |
| T133 | [1441](Cardozo/GeneralNPlayer.lean#L1441) | `iidExp_add` | CLOSED (0-sorry) | — |
| T134 | [1449](Cardozo/GeneralNPlayer.lean#L1449) | `iidExp_mul_const` | CLOSED (0-sorry) | — |
| T135 | [1457](Cardozo/GeneralNPlayer.lean#L1457) | `iidExp_id_of_mean_zero` | CLOSED (0-sorry) | — |
| T136 | [1466](Cardozo/GeneralNPlayer.lean#L1466) | `iidExp_sq_le` | CLOSED (0-sorry) | T133, T132, T135, T134 |
| T137 | [1494](Cardozo/GeneralNPlayer.lean#L1494) | `iidExp_pow4_le` | CLOSED (0-sorry) | T133, T132, T135, T131, T134, T136 |
| T138 | [1569](Cardozo/GeneralNPlayer.lean#L1569) | `iidExp_exceed_le` | CLOSED (0-sorry) | T131, T134, T137 |
| T139 | [1587](Cardozo/GeneralNPlayer.lean#L1587) | `sum_inv_sq_Icc_le` | CLOSED (0-sorry) | — |
| T140 | [1654](Cardozo/GeneralNPlayer.lean#L1654) | `monDriftSum_nil` | CLOSED (0-sorry) | — |
| T141 | [1658](Cardozo/GeneralNPlayer.lean#L1658) | `monDriftSum_cons_self` | CLOSED (0-sorry) | — |
| T142 | [1695](Cardozo/GeneralNPlayer.lean#L1695) | `firstAlarm_cons_of_some` | CLOSED (0-sorry) | — |
| T143 | [1701](Cardozo/GeneralNPlayer.lean#L1701) | `firstAlarm_eq_none_iff_pred` | CLOSED (0-sorry) | — |
| T144 | [1722](Cardozo/GeneralNPlayer.lean#L1722) | `firstAlarm_append_of_some` | CLOSED (0-sorry) | T142 |
| T145 | [1744](Cardozo/GeneralNPlayer.lean#L1744) | `stage_update_monitoringProfile_of_alarm` | CLOSED (0-sorry) | T144 |
| T146 | [1782](Cardozo/GeneralNPlayer.lean#L1782) | `condJointLaw_update_monitoringProfile_none` | CLOSED (0-sorry) | — |
| T147 | [1802](Cardozo/GeneralNPlayer.lean#L1802) | `abs_cumStage_mon_sub_supp_le` | CLOSED (0-sorry) | T115, T146, T094, T143, T132, T131, T141, T145, T011, T008 |
| T148 | [2214](Cardozo/GeneralNPlayer.lean#L2214) | `abs_cumStage_mon_sub_stat_le` | CLOSED (0-sorry) | T115, T094, T143, T132, T131, T019, T141, T011, T008 |
| T149 | [2522](Cardozo/GeneralNPlayer.lean#L2522) | `cumStage_supp_update_le` | CLOSED (0-sorry) | T016, T023, T020, T146, T094, T012, T143, T141, T031, T026, T025, T027, T145, T112, T014, T008 |
| T150 | [2795](Cardozo/GeneralNPlayer.lean#L2795) | `isUniformEquilibrium_of_safe_play` | CLOSED (0-sorry) | T148, T147, T020, T092, T149, T107, T029, T138, T033, T099, T139 |
| T151 | [2980](Cardozo/GeneralNPlayer.lean#L2980) | `continuous_prodWeight_sum` | CLOSED (0-sorry) | — |
| T152 | [3010](Cardozo/GeneralNPlayer.lean#L3010) | `continuous_soloProdWeight_sum` | CLOSED (0-sorry) | — |
| T153 | [3040](Cardozo/GeneralNPlayer.lean#L3040) | `productD_soloRow_pmf_eq` | CLOSED (0-sorry) | — |
| T154 | [3060](Cardozo/GeneralNPlayer.lean#L3060) | `exists_safe_play_of_safeProductProposition` | CLOSED (0-sorry) | T151, T152, T153, T028 |
| T155 | [3225](Cardozo/GeneralNPlayer.lean#L3225) | `exists_uniform_equilibrium_of_safeProductProposition` | CLOSED (0-sorry) | T154, T129, T150 |
| T156 | [3288](Cardozo/GeneralNPlayer.lean#L3288) | `treeStayProb_nonneg` | CLOSED (0-sorry) | T008 |
| T157 | [3297](Cardozo/GeneralNPlayer.lean#L3297) | `treeStayProb_le_one` | CLOSED (0-sorry) | T011, T156 |
| T158 | [3308](Cardozo/GeneralNPlayer.lean#L3308) | `treePayoff_succ` | CLOSED (0-sorry) | — |
| T159 | [3317](Cardozo/GeneralNPlayer.lean#L3317) | `abs_treePayoff_le` | CLOSED (0-sorry) | T016, T014, T008, T158 |
| T160 | [3343](Cardozo/GeneralNPlayer.lean#L3343) | `deviator_identification_bound` | CLOSED (0-sorry) | — |
| T161 | [3702](Cardozo/GeneralNPlayer.lean#L3702) | `leafHistFrom_length` | CLOSED (0-sorry) | — |
| T162 | [3710](Cardozo/GeneralNPlayer.lean#L3710) | `leafHistFrom_inj` | CLOSED (0-sorry) | — |
| T163 | [3761](Cardozo/GeneralNPlayer.lean#L3761) | `leafMass_nonneg` | CLOSED (0-sorry) | T008 |
| T164 | [3768](Cardozo/GeneralNPlayer.lean#L3768) | `leafMassDev_nonneg` | CLOSED (0-sorry) | T008 |
| T165 | [3777](Cardozo/GeneralNPlayer.lean#L3777) | `leafMassPair_nonneg` | CLOSED (0-sorry) | T008 |
| T166 | [3788](Cardozo/GeneralNPlayer.lean#L3788) | `sum_fin_succ_fun` | CLOSED (0-sorry) | — |
| T167 | [3802](Cardozo/GeneralNPlayer.lean#L3802) | `sum_leafMass_eq_treeStayProb` | CLOSED (0-sorry) | T166 |
| T168 | [3814](Cardozo/GeneralNPlayer.lean#L3814) | `sum_leafMassPair_le_one` | CLOSED (0-sorry) | T165, T011, T166 |
| T169 | [3840](Cardozo/GeneralNPlayer.lean#L3840) | `productD_solo_mul_solo` | CLOSED (0-sorry) | — |
| T170 | [3859](Cardozo/GeneralNPlayer.lean#L3859) | `leafMassDev_mul_leafMassDev` | CLOSED (0-sorry) | T169 |
| T171 | [3899](Cardozo/GeneralNPlayer.lean#L3899) | `behLeafExpect_le_const` | CLOSED (0-sorry) | T011, T008 |
| T172 | [3914](Cardozo/GeneralNPlayer.lean#L3914) | `behLeafExpect_add` | CLOSED (0-sorry) | — |
| T173 | [3938](Cardozo/GeneralNPlayer.lean#L3938) | `behLeafExpect_mul_const` | CLOSED (0-sorry) | — |
| T174 | [3959](Cardozo/GeneralNPlayer.lean#L3959) | `behLeafExpect_mono` | CLOSED (0-sorry) | T008 |
| T175 | [3974](Cardozo/GeneralNPlayer.lean#L3974) | `exists_purePlan_ge_behLeafExpect` | CLOSED (0-sorry) | T008, T166 |
| T176 | [4030](Cardozo/GeneralNPlayer.lean#L4030) | `stage_update_treePunProfile_of_leaf` | CLOSED (0-sorry) | T162, T161 |
| T177 | [4079](Cardozo/GeneralNPlayer.lean#L4079) | `abs_cumStage_tree_sub_treePayoff_le` | CLOSED (0-sorry) | T115, T016, T094, T014, T008, T158 |
| T178 | [4179](Cardozo/GeneralNPlayer.lean#L4179) | `cumStage_update_tree_le` | CLOSED (0-sorry) | T016, T094, T014, T008 |
| T179 | [4285](Cardozo/GeneralNPlayer.lean#L4285) | `exists_uniform_equilibrium_of_mu_zero` | CLOSED (0-sorry) | T115, T177, T159, T092, T172, T171, T174, T173, T178, T160, T107, T175, T129, T033, T161, T170, T164, T165, T163, T112, T176, T168, T167, T156 |
| T180 | [4593](Cardozo/GeneralNPlayer.lean#L4593) | `oneStepResp_eq_sup'_linear` | CLOSED (0-sorry) | T027 |
| T181 | [4602](Cardozo/GeneralNPlayer.lean#L4602) | `oneStepResp_mono` | CLOSED (0-sorry) | T180, T026 |
| T182 | [4614](Cardozo/GeneralNPlayer.lean#L4614) | `abs_oneStepResp_sub_le` | CLOSED (0-sorry) | T180, T026, T025 |
| T183 | [4643](Cardozo/GeneralNPlayer.lean#L4643) | `le_oneStepResp_of_hasLowerMinmax` | CLOSED (0-sorry) | T181 |
| T184 | [4668](Cardozo/GeneralNPlayer.lean#L4668) | `exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy` | CLOSED (0-sorry) | T179, T155 |
| T185 | [4693](Cardozo/GeneralNPlayer.lean#L4693) | `unique_safe_reply` | CLOSED (0-sorry) | T031, T025 |
| T186 | [4734](Cardozo/GeneralNPlayer.lean#L4734) | `expect_rareSwitch` | CLOSED (0-sorry) | — |
| T187 | [4751](Cardozo/GeneralNPlayer.lean#L4751) | `soloRow_rareSwitch` | CLOSED (0-sorry) | — |
| T188 | [4765](Cardozo/GeneralNPlayer.lean#L4765) | `expect_two_switches` | CLOSED (0-sorry) | T186, T187 |
| T189 | [4774](Cardozo/GeneralNPlayer.lean#L4774) | `switchPolynomial_zero` | CLOSED (0-sorry) | — |
| T190 | [4779](Cardozo/GeneralNPlayer.lean#L4779) | `switchPolynomial_continuous` | CLOSED (0-sorry) | — |
| T191 | [4788](Cardozo/GeneralNPlayer.lean#L4788) | `two_controllers_harm_third_at_floor` | CLOSED (0-sorry) | T023, T188, T183, T187, T027, T190, T189, T185 |

### [Cardozo/LimitingMinmax.lean](Cardozo/LimitingMinmax.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T192 | [60](Cardozo/LimitingMinmax.lean#L60) | `coeff_polyTrunc` | CLOSED (0-sorry) | — |
| T193 | [75](Cardozo/LimitingMinmax.lean#L75) | `natDegree_polyTrunc_le` | CLOSED (0-sorry) | T192 |
| T194 | [83](Cardozo/LimitingMinmax.lean#L83) | `map_polyTrunc` | CLOSED (0-sorry) | T192 |
| T195 | [89](Cardozo/LimitingMinmax.lean#L89) | `polyTrunc_eq_self_of_natDegree_lt` | CLOSED (0-sorry) | T192 |
| T196 | [111](Cardozo/LimitingMinmax.lean#L111) | `pseudoRemAux_coeff_zero_above` | CLOSED (0-sorry) | — |
| T197 | [135](Cardozo/LimitingMinmax.lean#L135) | `natDegree_pseudoRem_lt` | CLOSED (0-sorry) | T196 |
| T198 | [146](Cardozo/LimitingMinmax.lean#L146) | `pseudoRemAux_spec` | CLOSED (0-sorry) | — |
| T199 | [161](Cardozo/LimitingMinmax.lean#L161) | `pseudoRem_spec` | CLOSED (0-sorry) | T198 |
| T200 | [176](Cardozo/LimitingMinmax.lean#L176) | `signOf_eq_lt` | CLOSED (0-sorry) | — |
| T201 | [179](Cardozo/LimitingMinmax.lean#L179) | `signOf_eq_eq` | CLOSED (0-sorry) | — |
| T202 | [185](Cardozo/LimitingMinmax.lean#L185) | `signOf_eq_gt` | CLOSED (0-sorry) | — |
| T203 | [191](Cardozo/LimitingMinmax.lean#L191) | `signOf_mul_eq` | CLOSED (0-sorry) | T201, T202, T200 |
| T204 | [216](Cardozo/LimitingMinmax.lean#L216) | `signOf_pow_eq` | CLOSED (0-sorry) | T203 |
| T205 | [223](Cardozo/LimitingMinmax.lean#L223) | `signOf_eq_of_mul_eq` | CLOSED (0-sorry) | T201, T202, T200, T203 |
| T206 | [235](Cardozo/LimitingMinmax.lean#L235) | `signOf_neg_eq` | CLOSED (0-sorry) | T203 |
| T207 | [239](Cardozo/LimitingMinmax.lean#L239) | `signOf_const_of_no_zero_Icc` | CLOSED (0-sorry) | T202, T200 |
| T208 | [254](Cardozo/LimitingMinmax.lean#L254) | `poly_strictMono_of_deriv_pos` | CLOSED (0-sorry) | — |
| T209 | [268](Cardozo/LimitingMinmax.lean#L268) | `poly_strictAnti_of_deriv_neg` | CLOSED (0-sorry) | T208 |
| T210 | [278](Cardozo/LimitingMinmax.lean#L278) | `poly_eventually_sign_atTop` | CLOSED (0-sorry) | T202, T200 |
| T211 | [303](Cardozo/LimitingMinmax.lean#L303) | `poly_eventually_sign_atBot` | CLOSED (0-sorry) | T210 |
| T212 | [340](Cardozo/LimitingMinmax.lean#L340) | `isSemialg_univ` | CLOSED (0-sorry) | — |
| T213 | [345](Cardozo/LimitingMinmax.lean#L345) | `isSemialg_empty` | CLOSED (0-sorry) | T212 |
| T214 | [348](Cardozo/LimitingMinmax.lean#L348) | `isSemialg_union` | CLOSED (0-sorry) | — |
| T215 | [353](Cardozo/LimitingMinmax.lean#L353) | `isSemialg_biInter` | CLOSED (0-sorry) | T212 |
| T216 | [365](Cardozo/LimitingMinmax.lean#L365) | `isSemialg_biUnion` | CLOSED (0-sorry) | T213, T214 |
| T217 | [377](Cardozo/LimitingMinmax.lean#L377) | `isSemialg_polyNeg` | CLOSED (0-sorry) | — |
| T218 | [384](Cardozo/LimitingMinmax.lean#L384) | `isSemialg_polyZero` | CLOSED (0-sorry) | T217 |
| T219 | [393](Cardozo/LimitingMinmax.lean#L393) | `isSemialg_polyLe` | CLOSED (0-sorry) | — |
| T220 | [400](Cardozo/LimitingMinmax.lean#L400) | `isSemialg_polyGe` | CLOSED (0-sorry) | T217 |
| T221 | [407](Cardozo/LimitingMinmax.lean#L407) | `isSemialg_polySign` | CLOSED (0-sorry) | T217, T218, T201, T202, T200 |
| T222 | [419](Cardozo/LimitingMinmax.lean#L419) | `evalParam_coeff` | CLOSED (0-sorry) | — |
| T223 | [423](Cardozo/LimitingMinmax.lean#L423) | `evalParam_natDegree_le` | CLOSED (0-sorry) | — |
| T224 | [428](Cardozo/LimitingMinmax.lean#L428) | `evalParam_derivative` | CLOSED (0-sorry) | — |
| T225 | [439](Cardozo/LimitingMinmax.lean#L439) | `mem_paramRootSet_iff` | CLOSED (0-sorry) | — |
| T226 | [460](Cardozo/LimitingMinmax.lean#L460) | `sortedRoots_pairwise` | CLOSED (0-sorry) | — |
| T227 | [464](Cardozo/LimitingMinmax.lean#L464) | `pairwise_lt_getElem_iff` | CLOSED (0-sorry) | — |
| T228 | [476](Cardozo/LimitingMinmax.lean#L476) | `mem_sortedRoots_iff` | CLOSED (0-sorry) | — |
| T229 | [491](Cardozo/LimitingMinmax.lean#L491) | `samplePtsAux_length` | CLOSED (0-sorry) | — |
| T230 | [495](Cardozo/LimitingMinmax.lean#L495) | `samplePts_length` | CLOSED (0-sorry) | T229 |
| T231 | [499](Cardozo/LimitingMinmax.lean#L499) | `samplePtsAux_ge_head` | CLOSED (0-sorry) | — |
| T232 | [514](Cardozo/LimitingMinmax.lean#L514) | `samplePtsAux_pairwise` | CLOSED (0-sorry) | T231 |
| T233 | [529](Cardozo/LimitingMinmax.lean#L529) | `samplePts_pairwise` | CLOSED (0-sorry) | T231, T232 |
| T234 | [537](Cardozo/LimitingMinmax.lean#L537) | `samplePtsAux_getElem_even` | CLOSED (0-sorry) | T229 |
| T235 | [547](Cardozo/LimitingMinmax.lean#L547) | `samplePts_getElem_odd` | CLOSED (0-sorry) | T234, T229, T230 |
| T236 | [555](Cardozo/LimitingMinmax.lean#L555) | `mem_samplePts_of_mem` | CLOSED (0-sorry) | T235, T230 |
| T237 | [568](Cardozo/LimitingMinmax.lean#L568) | `signVec_eq_of_no_root_Icc` | CLOSED (0-sorry) | T225, T228, T207 |
| T238 | [588](Cardozo/LimitingMinmax.lean#L588) | `exists_samplePt_same_cell` | CLOSED (0-sorry) | T231 |
| T239 | [645](Cardozo/LimitingMinmax.lean#L645) | `signVec_mem_signTable` | CLOSED (0-sorry) | T238, T236, T237, T226 |
| T240 | [656](Cardozo/LimitingMinmax.lean#L656) | `exists_real_of_mem_signTable` | CLOSED (0-sorry) | — |
| T241 | [669](Cardozo/LimitingMinmax.lean#L669) | `samplePts_even_mem_openCell` | CLOSED (0-sorry) | T227, T235, T230, T233 |
| T242 | [685](Cardozo/LimitingMinmax.lean#L685) | `openCell_no_root` | CLOSED (0-sorry) | T227 |
| T243 | [706](Cardozo/LimitingMinmax.lean#L706) | `mem_openCell_or_mem_roots` | CLOSED (0-sorry) | T227 |
| T244 | [766](Cardozo/LimitingMinmax.lean#L766) | `pairwise_lt_eq_map_of_order_bij` | CLOSED (0-sorry) | — |
| T245 | [826](Cardozo/LimitingMinmax.lean#L826) | `signTable_eq_of_root_bij` | CLOSED (0-sorry) | T244, T241, T235, T230, T226 |
| T246 | [889](Cardozo/LimitingMinmax.lean#L889) | `poly_openCell_of_deriv_pos` | CLOSED (0-sorry) | T211, T210, T208, T241, T230, T202, T200 |
| T247 | [1041](Cardozo/LimitingMinmax.lean#L1041) | `poly_openCell_of_deriv_neg` | CLOSED (0-sorry) | T246, T202, T200 |
| T248 | [1086](Cardozo/LimitingMinmax.lean#L1086) | `signTable_eq_of_subset` | CLOSED (0-sorry) | T240, T225, T228, T242, T244, T227, T210, T241, T235, T230, T201, T245, T237, T239, T226 |
| T249 | [1285](Cardozo/LimitingMinmax.lean#L1285) | `signTable_eq_of_lower_closure` | CLOSED (0-sorry) | T192, T222, T240, T243, T225, T228, T193, T242, T244, T227, T210, T247, T246, T199, T241, T235, T230, T201, T202, T200, T205, T203, T206, T204, T245, T248, T237, T239, T226 |
| T250 | [2188](Cardozo/LimitingMinmax.lean#L2188) | `exists_semialg_partition_signTable` | CLOSED (0-sorry) | T192, T222, T215, T221, T225, T228, T193, T197, T195, T249 |
| T251 | [2332](Cardozo/LimitingMinmax.lean#L2332) | `eval_evalParam_finSuccEquiv` | CLOSED (0-sorry) | — |
| T252 | [2354](Cardozo/LimitingMinmax.lean#L2354) | `isSemialg_eq_signSet` | CLOSED (0-sorry) | T202 |
| T253 | [2379](Cardozo/LimitingMinmax.lean#L2379) | `isSemialg_exists_finset_sign` | CLOSED (0-sorry) | T251, T240, T250, T216, T239 |
| T254 | [2417](Cardozo/LimitingMinmax.lean#L2417) | `isSemialg_proj` | CLOSED (0-sorry) | T216, T252, T253 |
| T255 | [2440](Cardozo/LimitingMinmax.lean#L2440) | `isSemialg_proj_iter` | CLOSED (0-sorry) | T254 |
| T256 | [2542](Cardozo/LimitingMinmax.lean#L2542) | `isSemialg_one_eventually_const` | CLOSED (0-sorry) | T251, T252, T207 |
| T257 | [2612](Cardozo/LimitingMinmax.lean#L2612) | `soloScore_add_u_eq` | CLOSED (0-sorry) | — |
| T258 | [2628](Cardozo/LimitingMinmax.lean#L2628) | `isSemialg_upper_minmax_set` | CLOSED (0-sorry) | T215, T220, T219, T218, T255 |
| T259 | [2757](Cardozo/LimitingMinmax.lean#L2757) | `exists_limiting_minmax` | CLOSED (0-sorry) | T023, T020, T021, T256, T258, T257 |

### [Cardozo/TreePrice.lean](Cardozo/TreePrice.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T260 | [30](Cardozo/TreePrice.lean#L30) | `prependRow_suffix` | CLOSED (0-sorry) | T111, T158 |
| T261 | [57](Cardozo/TreePrice.lean#L57) | `expect_stay_mul` | CLOSED (0-sorry) | T014 |
| T262 | [66](Cardozo/TreePrice.lean#L66) | `oneStepAux_linear` | CLOSED (0-sorry) | — |
| T263 | [79](Cardozo/TreePrice.lean#L79) | `prependRow_values` | CLOSED (0-sorry) | T261, T180, T260, T158 |
| T264 | [133](Cardozo/TreePrice.lean#L133) | `treeCosts_nonempty` | CLOSED (0-sorry) | — |
| T265 | [137](Cardozo/TreePrice.lean#L137) | `treePrice_le_cost` | CLOSED (0-sorry) | T156 |
| T266 | [149](Cardozo/TreePrice.lean#L149) | `TreeGap.base_lower` | CLOSED (0-sorry) | T156 |
| T267 | [167](Cardozo/TreePrice.lean#L167) | `prependRow_base` | CLOSED (0-sorry) | T022, T262, T263 |
| T268 | [180](Cardozo/TreePrice.lean#L180) | `AuxNash.penalty_le` | CLOSED (0-sorry) | T182, T181, T263 |
| T269 | [199](Cardozo/TreePrice.lean#L199) | `AuxNash.maps_box` | CLOSED (0-sorry) | T023, T182, T022, T021, T183, T262, T181 |
| T270 | [220](Cardozo/TreePrice.lean#L220) | `treePrice_leaf` | CLOSED (0-sorry) | T265 |
| T271 | [242](Cardozo/TreePrice.lean#L242) | `treePrice_descent` | CLOSED (0-sorry) | T269, T268, T266, T022, T021, T267, T264, T265, T270, T156 |
| T272 | [263](Cardozo/TreePrice.lean#L263) | `treePrice_variation` | CLOSED (0-sorry) | T264, T265 |
| T273 | [280](Cardozo/TreePrice.lean#L280) | `continuous_treePrice` | CLOSED (0-sorry) | T272 |
| T274 | [317](Cardozo/TreePrice.lean#L317) | `TreeGap.exists_priceMinimum` | CLOSED (0-sorry) | T269, T023, T273, T021, T262, T271 |
| T275 | [353](Cardozo/TreePrice.lean#L353) | `priceMinimum_of_not_vanishing` | CLOSED (0-sorry) | T274 |
| T276 | [382](Cardozo/TreePrice.lean#L382) | `firstFloor_of_minmax` | CLOSED (0-sorry) | T191 |
| T277 | [392](Cardozo/TreePrice.lean#L392) | `vanishingTreeError_of_positive_aux` | CLOSED (0-sorry) | T275 |

### [Cardozo/TwoAndThreePlayer.lean](Cardozo/TwoAndThreePlayer.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T278 | [72](Cardozo/TwoAndThreePlayer.lean#L72) | `soloRow_uniquePureRow` | CLOSED (0-sorry) | — |
| T279 | [84](Cardozo/TwoAndThreePlayer.lean#L84) | `exists_uniform_equilibrium_absorbing_card_le_one` | CLOSED (0-sorry) | T012, T033, T109, T108, T278, T027 |
| T280 | [229](Cardozo/TwoAndThreePlayer.lean#L229) | `productD_pureQuittingRow` | CLOSED (0-sorry) | — |
| T281 | [233](Cardozo/TwoAndThreePlayer.lean#L233) | `soloRow_pureQuittingRow` | CLOSED (0-sorry) | — |
| T282 | [255](Cardozo/TwoAndThreePlayer.lean#L255) | `expect_quittingMixedRow_coord` | CLOSED (0-sorry) | — |
| T283 | [268](Cardozo/TwoAndThreePlayer.lean#L268) | `quitting_exitProb_none` | CLOSED (0-sorry) | — |
| T284 | [280](Cardozo/TwoAndThreePlayer.lean#L280) | `quitting_exitReward_none` | CLOSED (0-sorry) | — |
| T285 | [319](Cardozo/TwoAndThreePlayer.lean#L319) | `quitting_stagePayoff_none` | CLOSED (0-sorry) | — |
| T286 | [340](Cardozo/TwoAndThreePlayer.lean#L340) | `quitting_allContinue_isUniformEquilibrium` | CLOSED (0-sorry) | T108, T280, T283, T284, T285, T281, T001 |
| T287 | [407](Cardozo/TwoAndThreePlayer.lean#L407) | `quitting_multiQuit_isUniformEquilibrium` | CLOSED (0-sorry) | T109, T280, T283, T284, T281, T001 |
| T288 | [469](Cardozo/TwoAndThreePlayer.lean#L469) | `quitting_singleMixer_isUniformEquilibrium` | CLOSED (0-sorry) | T012, T282, T109, T280, T283, T284, T285, T001 |
| T289 | [731](Cardozo/TwoAndThreePlayer.lean#L731) | `twoPlayer_singleQuit_isUniformEquilibrium` | CLOSED (0-sorry) | T109, T280, T283, T284, T285, T281, T001 |
| T290 | [852](Cardozo/TwoAndThreePlayer.lean#L852) | `twoPlayer_stageZeroThreat_isUniformEquilibrium` | CLOSED (0-sorry) | T003, T092, T104, T096, T107, T282, T033, T280, T283, T284, T285, T281, T089, T014, T001 |
| T291 | [1236](Cardozo/TwoAndThreePlayer.lean#L1236) | `exists_uniform_equilibrium_quitting_card_le_two` | CLOSED (0-sorry) | T279, T286, T287, T288, T289, T290, T001 |
| T292 | [1394](Cardozo/TwoAndThreePlayer.lean#L1394) | `hasPunishment_of_stationary_cap` | CLOSED (0-sorry) | T092, T095, T106 |
| T293 | [1419](Cardozo/TwoAndThreePlayer.lean#L1419) | `threePlayer_lShape_isUniformEquilibrium` | CLOSED (0-sorry) | T020, T292, T150 |
| T294 | [1467](Cardozo/TwoAndThreePlayer.lean#L1467) | `solanVieille2002_isAbsorbingGame` | CLOSED (0-sorry) | T001 |
| T295 | [1478](Cardozo/TwoAndThreePlayer.lean#L1478) | `sv_stage_phase_invariant` | CLOSED (0-sorry) | — |
| T296 | [1497](Cardozo/TwoAndThreePlayer.lean#L1497) | `sv_stage_zero_even_odd` | CLOSED (0-sorry) | T285 |
| T297 | [1568](Cardozo/TwoAndThreePlayer.lean#L1568) | `sv_stage_succ_even_odd` | CLOSED (0-sorry) | T283, T284, T285, T294, T089, T014, T295, T296 |
| T298 | [1642](Cardozo/TwoAndThreePlayer.lean#L1642) | `solanVieille2002_delivers_discounted_of_gt_regret` | CLOSED (0-sorry) | T007, T285, T294, T295, T297, T296 |

### [CardozoAbsorbing2026.lean](CardozoAbsorbing2026.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T299 | [32](CardozoAbsorbing2026.lean#L32) | `CardozoAbsorbing2026.exists_limiting_minmax` | CLOSED (0-sorry) | T259 |
| T300 | [47](CardozoAbsorbing2026.lean#L47) | `CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum` | OPEN (sorry) | — |
| T301 | [61](CardozoAbsorbing2026.lean#L61) | `CardozoAbsorbing2026.safeProductProposition_of_floor_selection` | CLOSED (0-sorry) | T276, T275 |
| T302 | [79](CardozoAbsorbing2026.lean#L79) | `CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError` | OPEN (sorry) | T300, T301 |
| T303 | [91](CardozoAbsorbing2026.lean#L91) | `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite` | OPEN (sorry) | T279, T184, T299, T302 |
| T304 | [103](CardozoAbsorbing2026.lean#L103) | `CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite` | OPEN (sorry) | T291, T303, T001 |

## Lean proof audit

The audit used `import all` on the eight modules and issued `#print axioms` for each source declaration. Each closed result uses a subset of `{propext, Classical.choice, Quot.sound}`. Output is grouped by module in declaration order. The four open entries are included to show the dependency on `sorryAx`.

### Cardozo/AbsorbingModel.lean (34)

```text
'Uniform.Frontier.CardozoAbsorbing2026.quittingGame_isAbsorbingGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.payoff_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_absorbingPayoff_le_payoffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stream_eq_absorbingPayoff_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.average_stream_eq_absorbingPayoff_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.discounted_stream_eq_absorbingPayoff_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_add_sum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_eq_sum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stayProb_add_exitProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exitProb_eq_zero_iff_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_exitReward_le_exitProb_mul_payoffBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.exitReward_eq_zero_of_exitProb_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.stationaryProfile_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.jointLaw_stationaryProfile_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_liveMean_le_payoffBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hazard_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hazard_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_expectedExitReward_le_hazard_mul_payoffBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.expectedExitReward_eq_zero_of_isSafeProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloScore_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloScore_anti_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_soloLiveMean_eq_liveMean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_soloHazard_eq_hazard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloHazard_eq_zero_of_isSafeProduct_of_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.delivers_average_of_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibriumPayoff_extend_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.eq_absorbingPayoff_of_isUniformEquilibriumPayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Cardozo/BrouwerDegree.lean (54)

```text
'Uniform.Frontier.Cardozo.poly_ne_zero_eventually_ne_zero_zeroPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.poly_sign_const_zeroPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.perturb_linear_poly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eval_perturb_linear_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.det_homMat_eq_det_edgeMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.homMat_mulVec_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.eval_baryPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.baryPoly_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.perturbVec_not_in_affineHull_of_det_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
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
'Uniform.Frontier.Cardozo.cellDeg_refine_plInterp' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Uniform.Frontier.Cardozo.abs_average_stationary_sub_receipt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.discounted_stationary_live_eq_cardozo_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.centeredCum_le_of_step_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.average_update_stationary_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_slack_of_bestSoloReceiptLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_nat_threshold_of_const_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibrium_of_stationary_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibrium_of_stationary_pos_hazard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.postHistory_eq_nil_of_length' depends on axioms: [propext]
'Uniform.Frontier.Cardozo.postHistory_cons_of_le' depends on axioms: [propext, Quot.sound]
'Uniform.Frontier.Cardozo.stage_update_shiftProfile_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Uniform.Frontier.Cardozo.centeredCum_eq_liveEndDrift_add_sum_exitExcess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.abs_exitExcess_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.potVEnd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.mul_liveDrift_le_potVEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.hasPunishment_of_hasUpperMinmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_two_guarantees_of_hasLowerMinmax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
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
'Uniform.Frontier.Cardozo.stage_update_monitoringProfile_of_alarm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.condJointLaw_update_monitoringProfile_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_mon_sub_supp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_mon_sub_stat_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_supp_update_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.isUniformEquilibrium_of_safe_play' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Uniform.Frontier.Cardozo.GeneralNPlayer.0.Uniform.Frontier.Cardozo.continuous_prodWeight_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Uniform.Frontier.Cardozo.GeneralNPlayer.0.Uniform.Frontier.Cardozo.continuous_soloProdWeight_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Uniform.Frontier.Cardozo.GeneralNPlayer.0.Uniform.Frontier.Cardozo.productD_soloRow_pmf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.exists_safe_play_of_safeProductProposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_of_safeProductProposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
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
'_private.Uniform.Frontier.Cardozo.GeneralNPlayer.0.Uniform.Frontier.Cardozo.sum_fin_succ_fun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.sum_leafMass_eq_treeStayProb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sum_leafMassPair_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.productD_solo_mul_solo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.leafMassDev_mul_leafMassDev' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_le_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_mul_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.behLeafExpect_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_purePlan_ge_behLeafExpect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.stage_update_treePunProfile_of_leaf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.abs_cumStage_tree_sub_treePayoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.cumStage_update_tree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_of_mu_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.oneStepResp_eq_sup'_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.oneStepResp_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.abs_oneStepResp_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.le_oneStepResp_of_hasLowerMinmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.unique_safe_reply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_rareSwitch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloRow_rareSwitch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_two_switches' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.switchPolynomial_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.switchPolynomial_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.two_controllers_harm_third_at_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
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
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_absorbing_card_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.productD_pureQuittingRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.soloRow_pureQuittingRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.expect_quittingMixedRow_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_exitProb_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_exitReward_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_stagePayoff_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.quitting_allContinue_isUniformEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.quitting_multiQuit_isUniformEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.quitting_singleMixer_isUniformEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.twoPlayer_singleQuit_isUniformEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.twoPlayer_stageZeroThreat_isUniformEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.exists_uniform_equilibrium_quitting_card_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.hasPunishment_of_stationary_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.threePlayer_lShape_isUniformEquilibrium' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.Cardozo.solanVieille2002_isAbsorbingGame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sv_stage_phase_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sv_stage_zero_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.sv_stage_succ_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### CardozoAbsorbing2026.lean (6)

```text
'Uniform.Frontier.CardozoAbsorbing2026.exists_limiting_minmax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.safeProductProposition_of_floor_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
```

## Repository gates

### `cd lean && lake build`

Exit 0

```text
Build completed successfully (3812 jobs).
```

### `bash scripts/check_examples_gates.sh`

Exit 0 using Git Bash at repository root. The transcript uses HTML character references for the three proof-escape names printed by Gate 1 so the plain-text source sweep stays meaningful. Decode the HTML inside the preformatted block to recover the exact output.

<pre>=== Gate 1: Forbidden proof-escape scan in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/ ===
PASS: zero sorry/&#97;dmit/&#110;ative_decide/&#111;fReduceBool in Uniform/ (excl. Frontier/), Uniform/Examples/, and UniformTest/
=== Gate 2: Uniform/Frontier/ isolation from root library and default build ===
PASS: Uniform/Frontier/ is unimported by root library and default build target
=== Gate 3: Frontier stub marker &amp; single-file sorry allowance ===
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
PASS: 87 audited theorems satisfy #print axioms &lt;= {propext, Classical.choice, Quot.sound}
ALL EXAMPLES GATES PASSED
</pre>
