# Cardozo frontier handoff

**UNPROVED** · 2026-12-26 · Lean 4.36.0 · baseline `f7ad9bf`

Of 335 named lemmas and theorems, **330 are closed** and **5 are open**. One proof has a placeholder and 4 further declarations depend on it. The default library and examples remain isolated. Passing the default build does not certify the Frontier.

## What is proved

* All absorbing games with at most one player and all binary quitting games with at most two players. General two-player absorbing games with arbitrary finite actions still lack an unconditional proof here.
* The three-player L-shaped sufficient conditions allow either individual switch to be profitable in live play. Against that switch the other controller can cap the deviator's payoff. The proof uses initial-history incentives and does not require continuation equilibria. There are also all-continue, multi-quitter and single-mixer criteria for arbitrary player counts.
* The four-player Solan–Vieille check supplies discounted delivery across all states for ε > 128/6475. It makes no claim for arbitrarily small ε.
* The semialgebraic proof of limiting minmax now supplies the original interface. The finite-tree argument proves descent by at least 2h times the hazard and excludes positive hazard at any auxiliary Nash equilibrium at a price minimum.
* The two-controller first-floor argument in [Cardozo §4.2](https://arxiv.org/pdf/2612.27766v1#page=12) is proved in `two_controllers_harm_third_at_floor`. Independent switches produce a quadratic loss for a sole safe reply. All other replies stay strictly negative near the baseline, contradicting the lower minmax bound. The conclusion is that the harmed player is also a controller.
* [CubeDegree](Cardozo/CubeDegree.lean) proves unit signed degree for the identity and bounded displacements, using the prism homotopy and outward signs. Compactness gives a fixed point on a finite cube. [ProtectedProduct](Cardozo/ProtectedProduct.lean) retracts to the mixed simplex and applies a continuous gain update. This gives a mixed Nash row at every continuation, an actual safe row at D, and strict floor selection when no pure profile has positive exit probability.
* [SafeLabels](Cardozo/SafeLabels.lean) enumerates isolated safe vertices and line targets on pure backgrounds. A canonical owner coordinate makes the split independent of the owner's action. The two-guarantee lemma protects the owner, and unique safe replies protect the noncontrollers. These statements do not guarantee a strict label at D.
* `slice_price_le` proves the finite-tree estimate given bounds on the signal's response and payoff data. `slice_min_of_no_descent` turns a local slice inequality into minimality along the slice, including on the boundary. `first_floor_segment` finds a controller where the segment to the joint receipt first hits a binding floor.
* [LabelTransport](Cardozo/LabelTransport.lean) proves persistence from the local comparison. Uniform continuity separates the lower component from the old minimum. A finite ball cover then gives a strictly decreasing count, and cardinality at the new minimum prevents loss of the old label. The top component is the whole box, so a positive count at D would give the desired witness at the lower corner.

## What the open comparison requires

The remaining statement concerns the particular list `safeLabels` and the actual price function. It asks for a positive count at D and for the following implication with a uniform Δ > 0. Suppose x is strict at the minimum v of a sublevel component V and loses strictness somewhere in V. At a level b ≥ L(v) + Δ there must be a component H inside V missing v. The label is absent somewhere in H and present at a point z in H where the number of strict labels is at most the number at a minimum of H.

[Cardozo §4.2](https://arxiv.org/pdf/2612.27766v1#page=12) uses early stopping at ℓ and near-minimizing suffixes. The repository's `treePrice` takes an infimum over fixed-depth trees. Realizing the signal bounds for this price or justifying a change of tree model is still required. The conditional slice estimates do not yet give (4) for this infimum. The remaining game-specific work includes exclusion of multi-controller roots at nonregular points and identification and excision of local root groups for [§§6–8](https://arxiv.org/pdf/2612.27766v1#page=18). Full-cube normalization alone cannot count those groups.

## Open statements

Only the first declaration below contains a literal `sorry`. The others have proof terms but use it transitively. The complete Lean signatures are reproduced from the source.

### T330 · `local_label_degree_comparison`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:45](CardozoAbsorbing2026.lean#L45) · proof hole on line 61

```lean
theorem local_label_degree_comparison
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀)
    (ℓ : I → ℝ) (hl : HasLimitingMinmax G s₀ ℓ)
    (h W : ℝ) (D : I → ℝ) (hh : 0 < h) (hsmall : h < 1 / 8)
    (gap : TreeGap G s₀ ℓ (2 * h)) (hm : PriceMinimum G s₀ ℓ h W D)
    (hf : FirstFloor G s₀ ℓ h)
    (hexit : ∃ b, 0 < exitProb G s₀ b)
    (hsafe : ∃ x, IsSafeProduct G s₀ x ∧ ∀ i, bestSoloReceiptLe G s₀ x i (D i))
    (hsingle : ∀ x, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) →
      (∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2)) →
      ∀ i j, IsController G s₀ x i → IsController G s₀ x j → i = j) :
    0 < (strictLabels G s₀ (safeLabels G s₀ ℓ) D).card ∧
      FirstLossComparison (priceBox G ℓ h) (fun E => treePrice G s₀ ℓ E h W)
        (strictLabels G s₀ (safeLabels G s₀ ℓ))
```

Identify a strict representative of the normalized degree at D. At the first loss, prove the lower-component comparison by separating the residual roots and computing their local degrees.

### T331 · `exists_strict_floor_of_priceMinimum`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:65](CardozoAbsorbing2026.lean#L65) · inherited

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

The no-exit branch and extraction of a strict protected row from the local comparison are proved. The positive-exit branch still invokes the comparison above.

### T333 · `exists_safeProductProposition_of_not_vanishingTreeError`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:110](CardozoAbsorbing2026.lean#L110) · inherited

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

### T334 · `exists_uniform_equilibrium_absorbing_finite`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:122](CardozoAbsorbing2026.lean#L122) · inherited

```lean
theorem exists_uniform_equilibrium_absorbing_finite
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v
```

The positive-error branch uses the open safe product implication. The limiting minmax vector and the vanishing-error branch are proved independently.

### T335 · `exists_uniform_equilibrium_quitting_finite`

**OPEN (sorry)** · [CardozoAbsorbing2026.lean:134](CardozoAbsorbing2026.lean#L134) · inherited

```lean
theorem exists_uniform_equilibrium_quitting_finite
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v
```

For more than two players this corollary invokes the open general absorbing-game theorem. The direct binary quitting result for at most two players is independent.

## Independent checks

Each command ran from `lean/`. The warning count is for direct Lean invocation. The named Frontier build also ran with Lake style linters enabled. The single placeholder warning belongs to the top-level file.

| Command | Exit | Warnings | Errors |
|---|---:|---:|---:|
| `lake env lean Uniform/Frontier/Cardozo/AbsorbingModel.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/BrouwerDegree.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/CubeDegree.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/ExitDecomposition.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/GeneralNPlayer.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/LabelTransport.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/LimitingMinmax.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/ProtectedProduct.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/SafeLabels.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/TreePrice.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/Cardozo/TwoAndThreePlayer.lean` | 0 | 0 | 0 |
| `lake env lean Uniform/Frontier/CardozoAbsorbing2026.lean` | 0 | 1 | 0 |

The Lean-only source scan has one match at [CardozoAbsorbing2026.lean:61](CardozoAbsorbing2026.lean#L61). The unfiltered directory scan also includes the status labels and the verbatim Gate 1 text in this ledger. No new external library imports were added. The pre-existing `Uniform.MathEconLib991*` imports refer to modules in this repository.

### `cd lean && lake build Uniform.Frontier.CardozoAbsorbing2026`

Exit 0

```text
✔ [5216/5229] Built Uniform.Frontier.Cardozo.BrouwerDegree (12s)
✔ [5218/5229] Built Uniform.Frontier.Cardozo.CubeDegree (6.8s)
✔ [5220/5229] Built Uniform.Frontier.Cardozo.LimitingMinmax (21s)
✔ [5222/5229] Built Uniform.Frontier.Cardozo.ProtectedProduct (7.2s)
✔ [5224/5229] Built Uniform.Frontier.Cardozo.SafeLabels (6.6s)
✔ [5226/5229] Built Uniform.Frontier.Cardozo.LabelTransport (6.7s)
⚠ [5228/5229] Built Uniform.Frontier.CardozoAbsorbing2026 (6.5s)
warning: Uniform/Frontier/CardozoAbsorbing2026.lean:45:8: declaration uses `sorry`
Build completed successfully (5229 jobs).
```

## Dependency DAG

Each row lists the IDs of its Frontier prerequisites. A dash means no named Frontier proof is needed. The graph has 664 edges. The audit follows the constants in Lean's elaborated proof terms and types, traverses generated auxiliaries and definitions to the next named lemma or theorem, and checks acyclicity. It includes private lemmas. Source lines refer to this snapshot.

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
| T039 | [141](Cardozo/BrouwerDegree.lean#L141) | `det_homMat_eq_det_edgeMat` | CLOSED (0-sorry) | — |
| T040 | [204](Cardozo/BrouwerDegree.lean#L204) | `homMat_mulVec_eq_iff` | CLOSED (0-sorry) | — |
| T041 | [229](Cardozo/BrouwerDegree.lean#L229) | `eval_baryPoly` | CLOSED (0-sorry) | T038 |
| T042 | [238](Cardozo/BrouwerDegree.lean#L238) | `baryPoly_ne_zero` | CLOSED (0-sorry) | T037 |
| T043 | [280](Cardozo/BrouwerDegree.lean#L280) | `perturbVec_not_in_affineHull_of_det_zero` | CLOSED (0-sorry) | T038, T037, T035 |
| T044 | [322](Cardozo/BrouwerDegree.lean#L322) | `sgnZ_neg` | CLOSED (0-sorry) | — |
| T045 | [326](Cardozo/BrouwerDegree.lean#L326) | `sgnZ_mul` | CLOSED (0-sorry) | — |
| T046 | [355](Cardozo/BrouwerDegree.lean#L355) | `simplexValDeg_eq_eventually` | CLOSED (0-sorry) | T042, T041, T043, T036 |
| T047 | [441](Cardozo/BrouwerDegree.lean#L441) | `det_submatrix_fullHomMat` | CLOSED (0-sorry) | — |
| T048 | [481](Cardozo/BrouwerDegree.lean#L481) | `fullHomMat_mulVec_cramer` | CLOSED (0-sorry) | T047 |
| T049 | [506](Cardozo/BrouwerDegree.lean#L506) | `sum_faceValDeg_eq_zero` | CLOSED (0-sorry) | T047, T048, T040, T045, T046 |
| T050 | [852](Cardozo/BrouwerDegree.lean#L852) | `finRotate_apply_last` | CLOSED (0-sorry) | — |
| T051 | [855](Cardozo/BrouwerDegree.lean#L855) | `finRotate_apply_castSucc` | CLOSED (0-sorry) | — |
| T052 | [859](Cardozo/BrouwerDegree.lean#L859) | `finRotate_symm_apply_zero` | CLOSED (0-sorry) | T050 |
| T053 | [863](Cardozo/BrouwerDegree.lean#L863) | `finRotate_symm_apply_succ` | CLOSED (0-sorry) | T051 |
| T054 | [869](Cardozo/BrouwerDegree.lean#L869) | `kuhnNeighbor_involutive` | CLOSED (0-sorry) | T050, T052 |
| T055 | [912](Cardozo/BrouwerDegree.lean#L912) | `kuhnNeighbor_face_vertices` | CLOSED (0-sorry) | T051, T050, T053, T052 |
| T056 | [977](Cardozo/BrouwerDegree.lean#L977) | `kuhnNeighbor_sign` | CLOSED (0-sorry) | — |
| T057 | [1016](Cardozo/BrouwerDegree.lean#L1016) | `norm_perturbVec_le` | CLOSED (0-sorry) | — |
| T058 | [1027](Cardozo/BrouwerDegree.lean#L1027) | `simplexValDeg_eq_zero_of_ball` | CLOSED (0-sorry) | T040, T057, T046 |
| T059 | [1086](Cardozo/BrouwerDegree.lean#L1086) | `permExtendZero_zero` | CLOSED (0-sorry) | — |
| T060 | [1088](Cardozo/BrouwerDegree.lean#L1088) | `permExtendZero_succ` | CLOSED (0-sorry) | — |
| T061 | [1091](Cardozo/BrouwerDegree.lean#L1091) | `permExtendZero_symm_zero` | CLOSED (0-sorry) | — |
| T062 | [1094](Cardozo/BrouwerDegree.lean#L1094) | `permExtendZero_symm_succ` | CLOSED (0-sorry) | — |
| T063 | [1097](Cardozo/BrouwerDegree.lean#L1097) | `permExtendZero_mul` | CLOSED (0-sorry) | — |
| T064 | [1102](Cardozo/BrouwerDegree.lean#L1102) | `permExtendZero_one` | CLOSED (0-sorry) | — |
| T065 | [1106](Cardozo/BrouwerDegree.lean#L1106) | `permExtendZero_swap` | CLOSED (0-sorry) | — |
| T066 | [1122](Cardozo/BrouwerDegree.lean#L1122) | `sign_permExtendZero` | CLOSED (0-sorry) | T063, T064, T065 |
| T067 | [1135](Cardozo/BrouwerDegree.lean#L1135) | `permExtendLast_last` | CLOSED (0-sorry) | — |
| T068 | [1139](Cardozo/BrouwerDegree.lean#L1139) | `permExtendLast_castSucc` | CLOSED (0-sorry) | — |
| T069 | [1143](Cardozo/BrouwerDegree.lean#L1143) | `sign_permExtendLast` | CLOSED (0-sorry) | T066 |
| T070 | [1150](Cardozo/BrouwerDegree.lean#L1150) | `sum_eq_zero_of_neg_involution` | CLOSED (0-sorry) | — |
| T071 | [1173](Cardozo/BrouwerDegree.lean#L1173) | `cellDeg_homotopy_eq` | CLOSED (0-sorry) | T052, T055, T054, T056, T068, T067, T069, T066, T070, T049 |
| T072 | [1553](Cardozo/BrouwerDegree.lean#L1553) | `sum_kuhnBary` | CLOSED (0-sorry) | — |
| T073 | [1562](Cardozo/BrouwerDegree.lean#L1562) | `sum_kuhnBary_gt` | CLOSED (0-sorry) | — |
| T074 | [1600](Cardozo/BrouwerDegree.lean#L1600) | `homMat_kuhnPt_mulVec_kuhnBary` | CLOSED (0-sorry) | T040, T072, T073 |
| T075 | [1619](Cardozo/BrouwerDegree.lean#L1619) | `det_homMat_kuhnPt` | CLOSED (0-sorry) | T039 |
| T076 | [1667](Cardozo/BrouwerDegree.lean#L1667) | `det_homMat_kuhnPt_ne_zero` | CLOSED (0-sorry) | T075 |
| T077 | [1685](Cardozo/BrouwerDegree.lean#L1685) | `norm_canonPt_sub_le` | CLOSED (0-sorry) | — |
| T078 | [1717](Cardozo/BrouwerDegree.lean#L1717) | `threshList_pairwise` | CLOSED (0-sorry) | — |
| T079 | [1721](Cardozo/BrouwerDegree.lean#L1721) | `threshList_length_ge_two` | CLOSED (0-sorry) | — |
| T080 | [1733](Cardozo/BrouwerDegree.lean#L1733) | `mem_threshList_bounds` | CLOSED (0-sorry) | — |
| T081 | [1744](Cardozo/BrouwerDegree.lean#L1744) | `threshList_getElem_zero` | CLOSED (0-sorry) | T080, T079, T078 |
| T082 | [1757](Cardozo/BrouwerDegree.lean#L1757) | `threshList_getElem_last` | CLOSED (0-sorry) | T080, T079, T078 |
| T083 | [1785](Cardozo/BrouwerDegree.lean#L1785) | `norm_plInterp_sub_le` | CLOSED (0-sorry) | T077, T082, T081, T079, T078 |
| T084 | [1848](Cardozo/BrouwerDegree.lean#L1848) | `plInterp_eq_simplex_affine` | CLOSED (0-sorry) | T080, T079, T078 |
| T085 | [2155](Cardozo/BrouwerDegree.lean#L2155) | `parentPerm_key_lt` | CLOSED (0-sorry) | — |
| T086 | [2195](Cardozo/BrouwerDegree.lean#L2195) | `perm_eq_of_strictAnti` | CLOSED (0-sorry) | — |
| T087 | [2238](Cardozo/BrouwerDegree.lean#L2238) | `kuhnPt_fine_mem_coarse` | CLOSED (0-sorry) | T085 |
| T088 | [2294](Cardozo/BrouwerDegree.lean#L2294) | `kuhnBary_pos_iff` | CLOSED (0-sorry) | — |
| T089 | [2346](Cardozo/BrouwerDegree.lean#L2346) | `cellDeg_refine_plInterp` | CLOSED (0-sorry) | T075, T076, T038, T074, T040, T088, T087, T085, T086, T037, T084, T035, T045, T046, T072, T079 |

### [Cardozo/CubeDegree.lean](Cardozo/CubeDegree.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T090 | [27](Cardozo/CubeDegree.lean#L27) | `simplexValDeg_identity` | CLOSED (0-sorry) | T075, T076, T074, T088, T086, T046 |
| T091 | [80](Cardozo/CubeDegree.lean#L80) | `cellDeg_identity` | CLOSED (0-sorry) | T090 |
| T092 | [91](Cardozo/CubeDegree.lean#L91) | `simplexValDeg_zero_of_sign` | CLOSED (0-sorry) | T040, T046 |
| T093 | [115](Cardozo/CubeDegree.lean#L115) | `mem_degreeCells` | CLOSED (0-sorry) | — |
| T094 | [119](Cardozo/CubeDegree.lean#L119) | `kuhnNeighbor_step` | CLOSED (0-sorry) | — |
| T095 | [126](Cardozo/CubeDegree.lean#L126) | `cellDeg_displacement` | CLOSED (0-sorry) | T071, T091, T094, T093, T092 |
| T096 | [186](Cardozo/CubeDegree.lean#L186) | `degreeCells_bounds` | CLOSED (0-sorry) | T093 |
| T097 | [208](Cardozo/CubeDegree.lean#L208) | `cube_fixedPoint` | CLOSED (0-sorry) | T095, T096, T058 |
| T098 | [235](Cardozo/CubeDegree.lean#L235) | `finite_fixedPoint` | CLOSED (0-sorry) | T097 |

### [Cardozo/ExitDecomposition.lean](Cardozo/ExitDecomposition.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T099 | [59](Cardozo/ExitDecomposition.lean#L59) | `stage_succ_live_eq` | CLOSED (0-sorry) | T004 |
| T100 | [83](Cardozo/ExitDecomposition.lean#L83) | `stage_succ_live_update_eq` | CLOSED (0-sorry) | T099 |
| T101 | [101](Cardozo/ExitDecomposition.lean#L101) | `cumStage_zero` | CLOSED (0-sorry) | — |
| T102 | [107](Cardozo/ExitDecomposition.lean#L107) | `average_stream_eq_cumStage_div` | CLOSED (0-sorry) | — |
| T103 | [112](Cardozo/ExitDecomposition.lean#L112) | `cumStage_eq_absorbingPayoff_of_ne` | CLOSED (0-sorry) | T004 |
| T104 | [122](Cardozo/ExitDecomposition.lean#L122) | `cumStage_succ_live` | CLOSED (0-sorry) | T099 |
| T105 | [154](Cardozo/ExitDecomposition.lean#L154) | `centeredCum_zero` | CLOSED (0-sorry) | T101 |
| T106 | [160](Cardozo/ExitDecomposition.lean#L160) | `centeredCum_succ_live` | CLOSED (0-sorry) | T104, T014 |
| T107 | [192](Cardozo/ExitDecomposition.lean#L192) | `stage_stationary_history_indep` | CLOSED (0-sorry) | — |
| T108 | [217](Cardozo/ExitDecomposition.lean#L217) | `stream_stationary_succ_live` | CLOSED (0-sorry) | T019, T107, T099 |
| T109 | [245](Cardozo/ExitDecomposition.lean#L245) | `stream_stationary_safe_eq` | CLOSED (0-sorry) | T024, T019, T108 |
| T110 | [260](Cardozo/ExitDecomposition.lean#L260) | `stream_stationary_pos_hazard_eq` | CLOSED (0-sorry) | T019, T108 |
| T111 | [280](Cardozo/ExitDecomposition.lean#L280) | `sum_one_sub_pow_le_inv` | CLOSED (0-sorry) | — |
| T112 | [295](Cardozo/ExitDecomposition.lean#L295) | `abs_average_stationary_sub_receipt_le` | CLOSED (0-sorry) | T023, T020, T022, T110, T111 |
| T113 | [357](Cardozo/ExitDecomposition.lean#L357) | `discounted_stationary_live_eq_cardozo_ratio` | CLOSED (0-sorry) | T021, T019, T108 |
| T114 | [433](Cardozo/ExitDecomposition.lean#L433) | `centeredCum_le_of_step_potential` | CLOSED (0-sorry) | T106, T105, T008 |
| T115 | [467](Cardozo/ExitDecomposition.lean#L467) | `average_update_stationary_le` | CLOSED (0-sorry) | T102, T114, T018, T014 |
| T116 | [545](Cardozo/ExitDecomposition.lean#L545) | `exists_slack_of_bestSoloReceiptLe` | CLOSED (0-sorry) | T023, T020, T115, T025, T027 |
| T117 | [624](Cardozo/ExitDecomposition.lean#L624) | `exists_nat_threshold_of_const_div` | CLOSED (0-sorry) | — |
| T118 | [646](Cardozo/ExitDecomposition.lean#L646) | `isUniformEquilibrium_of_stationary_safe` | CLOSED (0-sorry) | T020, T117, T116, T033, T109 |
| T119 | [683](Cardozo/ExitDecomposition.lean#L683) | `isUniformEquilibrium_of_stationary_pos_hazard` | CLOSED (0-sorry) | T112, T023, T117, T116, T033 |
| T120 | [747](Cardozo/ExitDecomposition.lean#L747) | `postHistory_eq_nil_of_length` | CLOSED (0-sorry) | — |
| T121 | [755](Cardozo/ExitDecomposition.lean#L755) | `postHistory_cons_of_le` | CLOSED (0-sorry) | — |
| T122 | [773](Cardozo/ExitDecomposition.lean#L773) | `stage_update_shiftProfile_eq` | CLOSED (0-sorry) | T121, T120 |

### [Cardozo/GeneralNPlayer.lean](Cardozo/GeneralNPlayer.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T123 | [74](Cardozo/GeneralNPlayer.lean#L74) | `jointLaw_liveRowProfile` | CLOSED (0-sorry) | — |
| T124 | [83](Cardozo/GeneralNPlayer.lean#L83) | `condJointLaw_update_liveRowProfile` | CLOSED (0-sorry) | — |
| T125 | [98](Cardozo/GeneralNPlayer.lean#L98) | `abs_cumStage_le` | CLOSED (0-sorry) | — |
| T126 | [108](Cardozo/GeneralNPlayer.lean#L108) | `hasDerivAt_finset_prod` | CLOSED (0-sorry) | — |
| T127 | [175](Cardozo/GeneralNPlayer.lean#L175) | `exp_le_one_add_add_sq` | CLOSED (0-sorry) | — |
| T128 | [196](Cardozo/GeneralNPlayer.lean#L196) | `potU_pos` | CLOSED (0-sorry) | — |
| T129 | [199](Cardozo/GeneralNPlayer.lean#L199) | `potU_le` | CLOSED (0-sorry) | — |
| T130 | [205](Cardozo/GeneralNPlayer.lean#L205) | `potV_nonneg` | CLOSED (0-sorry) | — |
| T131 | [212](Cardozo/GeneralNPlayer.lean#L212) | `mul_le_potV` | CLOSED (0-sorry) | — |
| T132 | [225](Cardozo/GeneralNPlayer.lean#L225) | `potV_step_le` | CLOSED (0-sorry) | T127 |
| T133 | [351](Cardozo/GeneralNPlayer.lean#L351) | `liveDriftSum_nil` | CLOSED (0-sorry) | — |
| T134 | [355](Cardozo/GeneralNPlayer.lean#L355) | `liveDriftSum_cons_self` | CLOSED (0-sorry) | — |
| T135 | [390](Cardozo/GeneralNPlayer.lean#L390) | `centeredCum_eq_liveEndDrift_add_sum_exitExcess` | CLOSED (0-sorry) | T106, T101 |
| T136 | [433](Cardozo/GeneralNPlayer.lean#L433) | `abs_exitExcess_le` | CLOSED (0-sorry) | T016, T012, T014, T008 |
| T137 | [465](Cardozo/GeneralNPlayer.lean#L465) | `potVEnd_nonneg` | CLOSED (0-sorry) | T012, T130, T008 |
| T138 | [476](Cardozo/GeneralNPlayer.lean#L476) | `mul_liveDrift_le_potVEnd` | CLOSED (0-sorry) | T012, T134, T131, T014, T008 |
| T139 | [524](Cardozo/GeneralNPlayer.lean#L524) | `hasPunishment_of_hasUpperMinmax` | CLOSED (0-sorry) | T136, T135, T124, T134, T138, T129, T128, T137, T132, T014, T008 |
| T140 | [738](Cardozo/GeneralNPlayer.lean#L738) | `exists_two_guarantees_of_hasLowerMinmax` | CLOSED (0-sorry) | T023, T126, T022, T031, T026, T025, T027 |
| T141 | [1428](Cardozo/GeneralNPlayer.lean#L1428) | `iidExp_le_iidExp` | CLOSED (0-sorry) | — |
| T142 | [1434](Cardozo/GeneralNPlayer.lean#L1434) | `iidExp_const` | CLOSED (0-sorry) | — |
| T143 | [1441](Cardozo/GeneralNPlayer.lean#L1441) | `iidExp_add` | CLOSED (0-sorry) | — |
| T144 | [1449](Cardozo/GeneralNPlayer.lean#L1449) | `iidExp_mul_const` | CLOSED (0-sorry) | — |
| T145 | [1457](Cardozo/GeneralNPlayer.lean#L1457) | `iidExp_id_of_mean_zero` | CLOSED (0-sorry) | — |
| T146 | [1466](Cardozo/GeneralNPlayer.lean#L1466) | `iidExp_sq_le` | CLOSED (0-sorry) | T143, T142, T145, T144 |
| T147 | [1494](Cardozo/GeneralNPlayer.lean#L1494) | `iidExp_pow4_le` | CLOSED (0-sorry) | T143, T142, T145, T141, T144, T146 |
| T148 | [1569](Cardozo/GeneralNPlayer.lean#L1569) | `iidExp_exceed_le` | CLOSED (0-sorry) | T141, T144, T147 |
| T149 | [1587](Cardozo/GeneralNPlayer.lean#L1587) | `sum_inv_sq_Icc_le` | CLOSED (0-sorry) | — |
| T150 | [1654](Cardozo/GeneralNPlayer.lean#L1654) | `monDriftSum_nil` | CLOSED (0-sorry) | — |
| T151 | [1658](Cardozo/GeneralNPlayer.lean#L1658) | `monDriftSum_cons_self` | CLOSED (0-sorry) | — |
| T152 | [1695](Cardozo/GeneralNPlayer.lean#L1695) | `firstAlarm_cons_of_some` | CLOSED (0-sorry) | — |
| T153 | [1701](Cardozo/GeneralNPlayer.lean#L1701) | `firstAlarm_eq_none_iff_pred` | CLOSED (0-sorry) | — |
| T154 | [1722](Cardozo/GeneralNPlayer.lean#L1722) | `firstAlarm_append_of_some` | CLOSED (0-sorry) | T152 |
| T155 | [1744](Cardozo/GeneralNPlayer.lean#L1744) | `stage_update_monitoringProfile_of_alarm` | CLOSED (0-sorry) | T154 |
| T156 | [1782](Cardozo/GeneralNPlayer.lean#L1782) | `condJointLaw_update_monitoringProfile_none` | CLOSED (0-sorry) | — |
| T157 | [1802](Cardozo/GeneralNPlayer.lean#L1802) | `abs_cumStage_mon_sub_supp_le` | CLOSED (0-sorry) | T125, T156, T104, T153, T142, T141, T151, T155, T011, T008 |
| T158 | [2214](Cardozo/GeneralNPlayer.lean#L2214) | `abs_cumStage_mon_sub_stat_le` | CLOSED (0-sorry) | T125, T104, T153, T142, T141, T019, T151, T011, T008 |
| T159 | [2522](Cardozo/GeneralNPlayer.lean#L2522) | `cumStage_supp_update_le` | CLOSED (0-sorry) | T016, T023, T020, T156, T104, T012, T153, T151, T031, T026, T025, T027, T155, T122, T014, T008 |
| T160 | [2795](Cardozo/GeneralNPlayer.lean#L2795) | `isUniformEquilibrium_of_safe_play` | CLOSED (0-sorry) | T158, T157, T020, T102, T159, T117, T029, T148, T033, T109, T149 |
| T161 | [2980](Cardozo/GeneralNPlayer.lean#L2980) | `continuous_prodWeight_sum` | CLOSED (0-sorry) | — |
| T162 | [3010](Cardozo/GeneralNPlayer.lean#L3010) | `continuous_soloProdWeight_sum` | CLOSED (0-sorry) | — |
| T163 | [3040](Cardozo/GeneralNPlayer.lean#L3040) | `productD_soloRow_pmf_eq` | CLOSED (0-sorry) | — |
| T164 | [3060](Cardozo/GeneralNPlayer.lean#L3060) | `exists_safe_play_of_safeProductProposition` | CLOSED (0-sorry) | T161, T162, T163, T028 |
| T165 | [3225](Cardozo/GeneralNPlayer.lean#L3225) | `exists_uniform_equilibrium_of_safeProductProposition` | CLOSED (0-sorry) | T164, T139, T160 |
| T166 | [3288](Cardozo/GeneralNPlayer.lean#L3288) | `treeStayProb_nonneg` | CLOSED (0-sorry) | T008 |
| T167 | [3297](Cardozo/GeneralNPlayer.lean#L3297) | `treeStayProb_le_one` | CLOSED (0-sorry) | T011, T166 |
| T168 | [3308](Cardozo/GeneralNPlayer.lean#L3308) | `treePayoff_succ` | CLOSED (0-sorry) | — |
| T169 | [3317](Cardozo/GeneralNPlayer.lean#L3317) | `abs_treePayoff_le` | CLOSED (0-sorry) | T016, T014, T008, T168 |
| T170 | [3343](Cardozo/GeneralNPlayer.lean#L3343) | `deviator_identification_bound` | CLOSED (0-sorry) | — |
| T171 | [3702](Cardozo/GeneralNPlayer.lean#L3702) | `leafHistFrom_length` | CLOSED (0-sorry) | — |
| T172 | [3710](Cardozo/GeneralNPlayer.lean#L3710) | `leafHistFrom_inj` | CLOSED (0-sorry) | — |
| T173 | [3761](Cardozo/GeneralNPlayer.lean#L3761) | `leafMass_nonneg` | CLOSED (0-sorry) | T008 |
| T174 | [3768](Cardozo/GeneralNPlayer.lean#L3768) | `leafMassDev_nonneg` | CLOSED (0-sorry) | T008 |
| T175 | [3777](Cardozo/GeneralNPlayer.lean#L3777) | `leafMassPair_nonneg` | CLOSED (0-sorry) | T008 |
| T176 | [3788](Cardozo/GeneralNPlayer.lean#L3788) | `sum_fin_succ_fun` | CLOSED (0-sorry) | — |
| T177 | [3802](Cardozo/GeneralNPlayer.lean#L3802) | `sum_leafMass_eq_treeStayProb` | CLOSED (0-sorry) | T176 |
| T178 | [3814](Cardozo/GeneralNPlayer.lean#L3814) | `sum_leafMassPair_le_one` | CLOSED (0-sorry) | T175, T011, T176 |
| T179 | [3840](Cardozo/GeneralNPlayer.lean#L3840) | `productD_solo_mul_solo` | CLOSED (0-sorry) | — |
| T180 | [3859](Cardozo/GeneralNPlayer.lean#L3859) | `leafMassDev_mul_leafMassDev` | CLOSED (0-sorry) | T179 |
| T181 | [3899](Cardozo/GeneralNPlayer.lean#L3899) | `behLeafExpect_le_const` | CLOSED (0-sorry) | T011, T008 |
| T182 | [3914](Cardozo/GeneralNPlayer.lean#L3914) | `behLeafExpect_add` | CLOSED (0-sorry) | — |
| T183 | [3938](Cardozo/GeneralNPlayer.lean#L3938) | `behLeafExpect_mul_const` | CLOSED (0-sorry) | — |
| T184 | [3959](Cardozo/GeneralNPlayer.lean#L3959) | `behLeafExpect_mono` | CLOSED (0-sorry) | T008 |
| T185 | [3974](Cardozo/GeneralNPlayer.lean#L3974) | `exists_purePlan_ge_behLeafExpect` | CLOSED (0-sorry) | T008, T176 |
| T186 | [4030](Cardozo/GeneralNPlayer.lean#L4030) | `stage_update_treePunProfile_of_leaf` | CLOSED (0-sorry) | T172, T171 |
| T187 | [4079](Cardozo/GeneralNPlayer.lean#L4079) | `abs_cumStage_tree_sub_treePayoff_le` | CLOSED (0-sorry) | T125, T016, T104, T014, T008, T168 |
| T188 | [4179](Cardozo/GeneralNPlayer.lean#L4179) | `cumStage_update_tree_le` | CLOSED (0-sorry) | T016, T104, T014, T008 |
| T189 | [4285](Cardozo/GeneralNPlayer.lean#L4285) | `exists_uniform_equilibrium_of_mu_zero` | CLOSED (0-sorry) | T125, T187, T169, T102, T182, T181, T184, T183, T188, T170, T117, T185, T139, T033, T171, T180, T174, T175, T173, T122, T186, T178, T177, T166 |
| T190 | [4593](Cardozo/GeneralNPlayer.lean#L4593) | `oneStepResp_eq_sup'_linear` | CLOSED (0-sorry) | T027 |
| T191 | [4602](Cardozo/GeneralNPlayer.lean#L4602) | `oneStepResp_mono` | CLOSED (0-sorry) | T190, T026 |
| T192 | [4614](Cardozo/GeneralNPlayer.lean#L4614) | `abs_oneStepResp_sub_le` | CLOSED (0-sorry) | T190, T026, T025 |
| T193 | [4643](Cardozo/GeneralNPlayer.lean#L4643) | `le_oneStepResp_of_hasLowerMinmax` | CLOSED (0-sorry) | T191 |
| T194 | [4668](Cardozo/GeneralNPlayer.lean#L4668) | `exists_uniform_equilibrium_absorbing_of_cardozo_dichotomy` | CLOSED (0-sorry) | T189, T165 |
| T195 | [4693](Cardozo/GeneralNPlayer.lean#L4693) | `unique_safe_reply` | CLOSED (0-sorry) | T031, T025 |
| T196 | [4734](Cardozo/GeneralNPlayer.lean#L4734) | `expect_rareSwitch` | CLOSED (0-sorry) | — |
| T197 | [4751](Cardozo/GeneralNPlayer.lean#L4751) | `soloRow_rareSwitch` | CLOSED (0-sorry) | — |
| T198 | [4765](Cardozo/GeneralNPlayer.lean#L4765) | `expect_two_switches` | CLOSED (0-sorry) | T196, T197 |
| T199 | [4774](Cardozo/GeneralNPlayer.lean#L4774) | `switchPolynomial_zero` | CLOSED (0-sorry) | — |
| T200 | [4779](Cardozo/GeneralNPlayer.lean#L4779) | `switchPolynomial_continuous` | CLOSED (0-sorry) | — |
| T201 | [4788](Cardozo/GeneralNPlayer.lean#L4788) | `two_controllers_harm_third_at_floor` | CLOSED (0-sorry) | T023, T198, T193, T197, T027, T200, T199, T195 |

### [Cardozo/LabelTransport.lean](Cardozo/LabelTransport.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T202 | [42](Cardozo/LabelTransport.lean#L42) | `persistent_of_firstLoss` | CLOSED (0-sorry) | — |
| T203 | [91](Cardozo/LabelTransport.lean#L91) | `top_minComponent` | CLOSED (0-sorry) | — |
| T204 | [112](Cardozo/LabelTransport.lean#L112) | `strict_floor_of_local_count` | CLOSED (0-sorry) | T202, T283, T203 |

### [Cardozo/LimitingMinmax.lean](Cardozo/LimitingMinmax.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T205 | [62](Cardozo/LimitingMinmax.lean#L62) | `coeff_polyTrunc` | CLOSED (0-sorry) | — |
| T206 | [77](Cardozo/LimitingMinmax.lean#L77) | `natDegree_polyTrunc_le` | CLOSED (0-sorry) | T205 |
| T207 | [85](Cardozo/LimitingMinmax.lean#L85) | `map_polyTrunc` | CLOSED (0-sorry) | T205 |
| T208 | [91](Cardozo/LimitingMinmax.lean#L91) | `polyTrunc_eq_self_of_natDegree_lt` | CLOSED (0-sorry) | T205 |
| T209 | [113](Cardozo/LimitingMinmax.lean#L113) | `pseudoRemAux_coeff_zero_above` | CLOSED (0-sorry) | — |
| T210 | [137](Cardozo/LimitingMinmax.lean#L137) | `natDegree_pseudoRem_lt` | CLOSED (0-sorry) | T209 |
| T211 | [148](Cardozo/LimitingMinmax.lean#L148) | `pseudoRemAux_spec` | CLOSED (0-sorry) | — |
| T212 | [163](Cardozo/LimitingMinmax.lean#L163) | `pseudoRem_spec` | CLOSED (0-sorry) | T211 |
| T213 | [178](Cardozo/LimitingMinmax.lean#L178) | `signOf_eq_lt` | CLOSED (0-sorry) | — |
| T214 | [181](Cardozo/LimitingMinmax.lean#L181) | `signOf_eq_eq` | CLOSED (0-sorry) | — |
| T215 | [187](Cardozo/LimitingMinmax.lean#L187) | `signOf_eq_gt` | CLOSED (0-sorry) | — |
| T216 | [193](Cardozo/LimitingMinmax.lean#L193) | `signOf_mul_eq` | CLOSED (0-sorry) | T214, T215, T213 |
| T217 | [218](Cardozo/LimitingMinmax.lean#L218) | `signOf_pow_eq` | CLOSED (0-sorry) | T216 |
| T218 | [225](Cardozo/LimitingMinmax.lean#L225) | `signOf_eq_of_mul_eq` | CLOSED (0-sorry) | T214, T215, T213, T216 |
| T219 | [237](Cardozo/LimitingMinmax.lean#L237) | `signOf_neg_eq` | CLOSED (0-sorry) | T216 |
| T220 | [241](Cardozo/LimitingMinmax.lean#L241) | `signOf_const_of_no_zero_Icc` | CLOSED (0-sorry) | T215, T213 |
| T221 | [257](Cardozo/LimitingMinmax.lean#L257) | `poly_strictMono_of_deriv_pos` | CLOSED (0-sorry) | — |
| T222 | [272](Cardozo/LimitingMinmax.lean#L272) | `poly_strictAnti_of_deriv_neg` | CLOSED (0-sorry) | T221 |
| T223 | [282](Cardozo/LimitingMinmax.lean#L282) | `poly_eventually_sign_atTop` | CLOSED (0-sorry) | T215, T213 |
| T224 | [307](Cardozo/LimitingMinmax.lean#L307) | `poly_eventually_sign_atBot` | CLOSED (0-sorry) | T223 |
| T225 | [344](Cardozo/LimitingMinmax.lean#L344) | `isSemialg_univ` | CLOSED (0-sorry) | — |
| T226 | [349](Cardozo/LimitingMinmax.lean#L349) | `isSemialg_empty` | CLOSED (0-sorry) | T225 |
| T227 | [352](Cardozo/LimitingMinmax.lean#L352) | `isSemialg_union` | CLOSED (0-sorry) | — |
| T228 | [357](Cardozo/LimitingMinmax.lean#L357) | `isSemialg_biInter` | CLOSED (0-sorry) | T225 |
| T229 | [369](Cardozo/LimitingMinmax.lean#L369) | `isSemialg_biUnion` | CLOSED (0-sorry) | T226, T227 |
| T230 | [381](Cardozo/LimitingMinmax.lean#L381) | `isSemialg_polyNeg` | CLOSED (0-sorry) | — |
| T231 | [388](Cardozo/LimitingMinmax.lean#L388) | `isSemialg_polyZero` | CLOSED (0-sorry) | T230 |
| T232 | [397](Cardozo/LimitingMinmax.lean#L397) | `isSemialg_polyLe` | CLOSED (0-sorry) | — |
| T233 | [404](Cardozo/LimitingMinmax.lean#L404) | `isSemialg_polyGe` | CLOSED (0-sorry) | T230 |
| T234 | [411](Cardozo/LimitingMinmax.lean#L411) | `isSemialg_polySign` | CLOSED (0-sorry) | T230, T231, T214, T215, T213 |
| T235 | [423](Cardozo/LimitingMinmax.lean#L423) | `evalParam_coeff` | CLOSED (0-sorry) | — |
| T236 | [427](Cardozo/LimitingMinmax.lean#L427) | `evalParam_natDegree_le` | CLOSED (0-sorry) | — |
| T237 | [432](Cardozo/LimitingMinmax.lean#L432) | `evalParam_derivative` | CLOSED (0-sorry) | — |
| T238 | [443](Cardozo/LimitingMinmax.lean#L443) | `mem_paramRootSet_iff` | CLOSED (0-sorry) | — |
| T239 | [464](Cardozo/LimitingMinmax.lean#L464) | `sortedRoots_pairwise` | CLOSED (0-sorry) | — |
| T240 | [468](Cardozo/LimitingMinmax.lean#L468) | `pairwise_lt_getElem_iff` | CLOSED (0-sorry) | — |
| T241 | [480](Cardozo/LimitingMinmax.lean#L480) | `mem_sortedRoots_iff` | CLOSED (0-sorry) | — |
| T242 | [495](Cardozo/LimitingMinmax.lean#L495) | `samplePtsAux_length` | CLOSED (0-sorry) | — |
| T243 | [499](Cardozo/LimitingMinmax.lean#L499) | `samplePts_length` | CLOSED (0-sorry) | T242 |
| T244 | [503](Cardozo/LimitingMinmax.lean#L503) | `samplePtsAux_ge_head` | CLOSED (0-sorry) | — |
| T245 | [518](Cardozo/LimitingMinmax.lean#L518) | `samplePtsAux_pairwise` | CLOSED (0-sorry) | T244 |
| T246 | [533](Cardozo/LimitingMinmax.lean#L533) | `samplePts_pairwise` | CLOSED (0-sorry) | T244, T245 |
| T247 | [541](Cardozo/LimitingMinmax.lean#L541) | `samplePtsAux_getElem_even` | CLOSED (0-sorry) | T242 |
| T248 | [551](Cardozo/LimitingMinmax.lean#L551) | `samplePts_getElem_odd` | CLOSED (0-sorry) | T247, T242, T243 |
| T249 | [559](Cardozo/LimitingMinmax.lean#L559) | `mem_samplePts_of_mem` | CLOSED (0-sorry) | T248, T243 |
| T250 | [572](Cardozo/LimitingMinmax.lean#L572) | `signVec_eq_of_no_root_Icc` | CLOSED (0-sorry) | T238, T241, T220 |
| T251 | [592](Cardozo/LimitingMinmax.lean#L592) | `exists_samplePt_same_cell` | CLOSED (0-sorry) | T244 |
| T252 | [649](Cardozo/LimitingMinmax.lean#L649) | `signVec_mem_signTable` | CLOSED (0-sorry) | T251, T249, T250, T239 |
| T253 | [660](Cardozo/LimitingMinmax.lean#L660) | `exists_real_of_mem_signTable` | CLOSED (0-sorry) | — |
| T254 | [674](Cardozo/LimitingMinmax.lean#L674) | `samplePts_even_mem_openCell` | CLOSED (0-sorry) | T240, T248, T243, T246 |
| T255 | [690](Cardozo/LimitingMinmax.lean#L690) | `openCell_no_root` | CLOSED (0-sorry) | T240 |
| T256 | [711](Cardozo/LimitingMinmax.lean#L711) | `mem_openCell_or_mem_roots` | CLOSED (0-sorry) | T240 |
| T257 | [774](Cardozo/LimitingMinmax.lean#L774) | `pairwise_lt_eq_map_of_order_bij` | CLOSED (0-sorry) | — |
| T258 | [834](Cardozo/LimitingMinmax.lean#L834) | `signTable_eq_of_root_bij` | CLOSED (0-sorry) | T257, T254, T248, T243, T239 |
| T259 | [898](Cardozo/LimitingMinmax.lean#L898) | `poly_openCell_of_deriv_pos` | CLOSED (0-sorry) | T224, T223, T221, T254, T243, T215, T213 |
| T260 | [1054](Cardozo/LimitingMinmax.lean#L1054) | `poly_openCell_of_deriv_neg` | CLOSED (0-sorry) | T259, T215, T213 |
| T261 | [1103](Cardozo/LimitingMinmax.lean#L1103) | `signTable_eq_of_subset` | CLOSED (0-sorry) | T253, T238, T241, T255, T257, T240, T223, T254, T248, T243, T214, T258, T250, T252, T239 |
| T262 | [1302](Cardozo/LimitingMinmax.lean#L1302) | `signTable_eq_of_lower_closure` | CLOSED (0-sorry) | T205, T235, T253, T256, T238, T241, T206, T255, T257, T240, T223, T260, T259, T212, T254, T248, T243, T214, T215, T213, T218, T216, T219, T217, T258, T261, T250, T252, T239 |
| T263 | [2225](Cardozo/LimitingMinmax.lean#L2225) | `exists_semialg_partition_signTable` | CLOSED (0-sorry) | T205, T235, T228, T234, T238, T241, T206, T210, T208, T262 |
| T264 | [2379](Cardozo/LimitingMinmax.lean#L2379) | `eval_evalParam_finSuccEquiv` | CLOSED (0-sorry) | — |
| T265 | [2402](Cardozo/LimitingMinmax.lean#L2402) | `isSemialg_eq_signSet` | CLOSED (0-sorry) | T215 |
| T266 | [2427](Cardozo/LimitingMinmax.lean#L2427) | `isSemialg_exists_finset_sign` | CLOSED (0-sorry) | T264, T253, T263, T229, T252 |
| T267 | [2465](Cardozo/LimitingMinmax.lean#L2465) | `isSemialg_proj` | CLOSED (0-sorry) | T229, T265, T266 |
| T268 | [2488](Cardozo/LimitingMinmax.lean#L2488) | `isSemialg_proj_iter` | CLOSED (0-sorry) | T267 |
| T269 | [2593](Cardozo/LimitingMinmax.lean#L2593) | `isSemialg_one_eventually_const` | CLOSED (0-sorry) | T264, T265, T220 |
| T270 | [2665](Cardozo/LimitingMinmax.lean#L2665) | `soloScore_add_u_eq` | CLOSED (0-sorry) | — |
| T271 | [2681](Cardozo/LimitingMinmax.lean#L2681) | `isSemialg_upper_minmax_set` | CLOSED (0-sorry) | T228, T233, T232, T231, T268 |
| T272 | [2810](Cardozo/LimitingMinmax.lean#L2810) | `exists_limiting_minmax` | CLOSED (0-sorry) | T023, T020, T021, T269, T271, T270 |

### [Cardozo/ProtectedProduct.lean](Cardozo/ProtectedProduct.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T273 | [42](Cardozo/ProtectedProduct.lean#L42) | `toSimplex_pmf` | CLOSED (0-sorry) | — |
| T274 | [47](Cardozo/ProtectedProduct.lean#L47) | `continuous_toSimplex` | CLOSED (0-sorry) | — |
| T275 | [68](Cardozo/ProtectedProduct.lean#L68) | `gainUpdate_optimal` | CLOSED (0-sorry) | — |
| T276 | [103](Cardozo/ProtectedProduct.lean#L103) | `continuous_gainUpdate` | CLOSED (0-sorry) | — |
| T277 | [119](Cardozo/ProtectedProduct.lean#L119) | `exists_stage_nash` | CLOSED (0-sorry) | T276, T274, T098, T275, T273 |
| T278 | [163](Cardozo/ProtectedProduct.lean#L163) | `exists_auxNash` | CLOSED (0-sorry) | T277 |
| T279 | [178](Cardozo/ProtectedProduct.lean#L178) | `PriceMinimum.exists_safe` | CLOSED (0-sorry) | T278 |
| T280 | [185](Cardozo/ProtectedProduct.lean#L185) | `strict_floor_no_exit` | CLOSED (0-sorry) | T277, T017 |
| T281 | [207](Cardozo/ProtectedProduct.lean#L207) | `protects_noncontroller` | CLOSED (0-sorry) | T140, T012, T029, T028, T195 |
| T282 | [245](Cardozo/ProtectedProduct.lean#L245) | `protected_at_minimum_of_no_controllers` | CLOSED (0-sorry) | T279, T281 |
| T283 | [255](Cardozo/ProtectedProduct.lean#L255) | `protected_of_controller_tests` | CLOSED (0-sorry) | T281 |
| T284 | [269](Cardozo/ProtectedProduct.lean#L269) | `slice_price_le` | CLOSED (0-sorry) | T295 |
| T285 | [318](Cardozo/ProtectedProduct.lean#L318) | `slice_min_of_no_descent` | CLOSED (0-sorry) | — |
| T286 | [358](Cardozo/ProtectedProduct.lean#L358) | `first_floor_segment` | CLOSED (0-sorry) | — |
| T287 | [406](Cardozo/ProtectedProduct.lean#L406) | `exists_line_target` | CLOSED (0-sorry) | T140 |

### [Cardozo/SafeLabels.lean](Cardozo/SafeLabels.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T288 | [34](Cardozo/SafeLabels.lean#L34) | `lineSplit_protects` | CLOSED (0-sorry) | T287 |
| T289 | [64](Cardozo/SafeLabels.lean#L64) | `safeLabels_protected` | CLOSED (0-sorry) | T012, T288, T283, T028 |

### [Cardozo/TreePrice.lean](Cardozo/TreePrice.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T290 | [30](Cardozo/TreePrice.lean#L30) | `prependRow_suffix` | CLOSED (0-sorry) | T121, T168 |
| T291 | [57](Cardozo/TreePrice.lean#L57) | `expect_stay_mul` | CLOSED (0-sorry) | T014 |
| T292 | [66](Cardozo/TreePrice.lean#L66) | `oneStepAux_linear` | CLOSED (0-sorry) | — |
| T293 | [79](Cardozo/TreePrice.lean#L79) | `prependRow_values` | CLOSED (0-sorry) | T291, T190, T290, T168 |
| T294 | [133](Cardozo/TreePrice.lean#L133) | `treeCosts_nonempty` | CLOSED (0-sorry) | — |
| T295 | [137](Cardozo/TreePrice.lean#L137) | `treePrice_le_cost` | CLOSED (0-sorry) | T166 |
| T296 | [149](Cardozo/TreePrice.lean#L149) | `TreeGap.base_lower` | CLOSED (0-sorry) | T166 |
| T297 | [167](Cardozo/TreePrice.lean#L167) | `prependRow_base` | CLOSED (0-sorry) | T022, T292, T293 |
| T298 | [180](Cardozo/TreePrice.lean#L180) | `AuxNash.penalty_le` | CLOSED (0-sorry) | T192, T191, T293 |
| T299 | [199](Cardozo/TreePrice.lean#L199) | `AuxNash.maps_box` | CLOSED (0-sorry) | T023, T192, T022, T021, T193, T292, T191 |
| T300 | [220](Cardozo/TreePrice.lean#L220) | `treePrice_leaf` | CLOSED (0-sorry) | T295 |
| T301 | [242](Cardozo/TreePrice.lean#L242) | `treePrice_descent` | CLOSED (0-sorry) | T299, T298, T296, T022, T021, T297, T294, T295, T300, T166 |
| T302 | [263](Cardozo/TreePrice.lean#L263) | `treePrice_variation` | CLOSED (0-sorry) | T294, T295 |
| T303 | [280](Cardozo/TreePrice.lean#L280) | `continuous_treePrice` | CLOSED (0-sorry) | T302 |
| T304 | [317](Cardozo/TreePrice.lean#L317) | `TreeGap.exists_priceMinimum` | CLOSED (0-sorry) | T299, T023, T303, T021, T292, T301 |
| T305 | [353](Cardozo/TreePrice.lean#L353) | `priceMinimum_of_not_vanishing` | CLOSED (0-sorry) | T304 |
| T306 | [382](Cardozo/TreePrice.lean#L382) | `firstFloor_of_minmax` | CLOSED (0-sorry) | T201 |
| T307 | [392](Cardozo/TreePrice.lean#L392) | `vanishingTreeError_of_positive_aux` | CLOSED (0-sorry) | T305 |

### [Cardozo/TwoAndThreePlayer.lean](Cardozo/TwoAndThreePlayer.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T308 | [72](Cardozo/TwoAndThreePlayer.lean#L72) | `soloRow_uniquePureRow` | CLOSED (0-sorry) | — |
| T309 | [84](Cardozo/TwoAndThreePlayer.lean#L84) | `exists_uniform_equilibrium_absorbing_card_le_one` | CLOSED (0-sorry) | T012, T033, T119, T118, T308, T027 |
| T310 | [229](Cardozo/TwoAndThreePlayer.lean#L229) | `productD_pureQuittingRow` | CLOSED (0-sorry) | — |
| T311 | [233](Cardozo/TwoAndThreePlayer.lean#L233) | `soloRow_pureQuittingRow` | CLOSED (0-sorry) | — |
| T312 | [255](Cardozo/TwoAndThreePlayer.lean#L255) | `expect_quittingMixedRow_coord` | CLOSED (0-sorry) | — |
| T313 | [268](Cardozo/TwoAndThreePlayer.lean#L268) | `quitting_exitProb_none` | CLOSED (0-sorry) | — |
| T314 | [280](Cardozo/TwoAndThreePlayer.lean#L280) | `quitting_exitReward_none` | CLOSED (0-sorry) | — |
| T315 | [319](Cardozo/TwoAndThreePlayer.lean#L319) | `quitting_stagePayoff_none` | CLOSED (0-sorry) | — |
| T316 | [340](Cardozo/TwoAndThreePlayer.lean#L340) | `quitting_allContinue_isUniformEquilibrium` | CLOSED (0-sorry) | T118, T310, T313, T314, T315, T311, T001 |
| T317 | [407](Cardozo/TwoAndThreePlayer.lean#L407) | `quitting_multiQuit_isUniformEquilibrium` | CLOSED (0-sorry) | T119, T310, T313, T314, T311, T001 |
| T318 | [469](Cardozo/TwoAndThreePlayer.lean#L469) | `quitting_singleMixer_isUniformEquilibrium` | CLOSED (0-sorry) | T012, T312, T119, T310, T313, T314, T315, T001 |
| T319 | [731](Cardozo/TwoAndThreePlayer.lean#L731) | `twoPlayer_singleQuit_isUniformEquilibrium` | CLOSED (0-sorry) | T119, T310, T313, T314, T315, T311, T001 |
| T320 | [852](Cardozo/TwoAndThreePlayer.lean#L852) | `twoPlayer_stageZeroThreat_isUniformEquilibrium` | CLOSED (0-sorry) | T003, T102, T114, T106, T117, T312, T033, T310, T313, T314, T315, T311, T099, T014, T001 |
| T321 | [1236](Cardozo/TwoAndThreePlayer.lean#L1236) | `exists_uniform_equilibrium_quitting_card_le_two` | CLOSED (0-sorry) | T309, T316, T317, T318, T319, T320, T001 |
| T322 | [1394](Cardozo/TwoAndThreePlayer.lean#L1394) | `hasPunishment_of_stationary_cap` | CLOSED (0-sorry) | T102, T105, T116 |
| T323 | [1419](Cardozo/TwoAndThreePlayer.lean#L1419) | `threePlayer_lShape_isUniformEquilibrium` | CLOSED (0-sorry) | T020, T322, T160 |
| T324 | [1467](Cardozo/TwoAndThreePlayer.lean#L1467) | `solanVieille2002_isAbsorbingGame` | CLOSED (0-sorry) | T001 |
| T325 | [1478](Cardozo/TwoAndThreePlayer.lean#L1478) | `sv_stage_phase_invariant` | CLOSED (0-sorry) | — |
| T326 | [1497](Cardozo/TwoAndThreePlayer.lean#L1497) | `sv_stage_zero_even_odd` | CLOSED (0-sorry) | T315 |
| T327 | [1568](Cardozo/TwoAndThreePlayer.lean#L1568) | `sv_stage_succ_even_odd` | CLOSED (0-sorry) | T313, T314, T315, T324, T099, T014, T325, T326 |
| T328 | [1642](Cardozo/TwoAndThreePlayer.lean#L1642) | `solanVieille2002_delivers_discounted_of_gt_regret` | CLOSED (0-sorry) | T007, T315, T324, T325, T327, T326 |

### [CardozoAbsorbing2026.lean](CardozoAbsorbing2026.lean)

| ID | Line | Declaration | Status | Requires |
|---|---:|---|---|---|
| T329 | [33](CardozoAbsorbing2026.lean#L33) | `CardozoAbsorbing2026.exists_limiting_minmax` | CLOSED (0-sorry) | T272 |
| T330 | [45](CardozoAbsorbing2026.lean#L45) | `CardozoAbsorbing2026.local_label_degree_comparison` | OPEN (sorry) | — |
| T331 | [65](CardozoAbsorbing2026.lean#L65) | `CardozoAbsorbing2026.exists_strict_floor_of_priceMinimum` | OPEN (sorry) | T279, T012, T289, T280, T204, T330 |
| T332 | [92](CardozoAbsorbing2026.lean#L92) | `CardozoAbsorbing2026.safeProductProposition_of_floor_selection` | CLOSED (0-sorry) | T306, T305 |
| T333 | [110](CardozoAbsorbing2026.lean#L110) | `CardozoAbsorbing2026.exists_safeProductProposition_of_not_vanishingTreeError` | OPEN (sorry) | T331, T332 |
| T334 | [122](CardozoAbsorbing2026.lean#L122) | `CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite` | OPEN (sorry) | T309, T194, T329, T333 |
| T335 | [134](CardozoAbsorbing2026.lean#L134) | `CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite` | OPEN (sorry) | T321, T334, T001 |

## Lean proof audit

The audit used `import all` on all 12 modules and issued `#print axioms` for each named lemma and theorem. Each closed result uses a subset of `{propext, Classical.choice, Quot.sound}`. Output is grouped by module in declaration order. The 5 open entries are included to show the dependency on `sorryAx`.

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

### Cardozo/BrouwerDegree.lean (55)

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

### Cardozo/LabelTransport.lean (3)

```text
'Uniform.Frontier.Cardozo.persistent_of_firstLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.top_minComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Uniform.Frontier.Cardozo.strict_floor_of_local_count' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Uniform.Frontier.Cardozo.protected_at_minimum_of_no_controllers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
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

### CardozoAbsorbing2026.lean (7)

```text
'Uniform.Frontier.CardozoAbsorbing2026.exists_limiting_minmax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Uniform.Frontier.CardozoAbsorbing2026.local_label_degree_comparison' depends on axioms: [propext,
 sorryAx,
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

Exit 0 using Git Bash at repository root.

```text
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
```
