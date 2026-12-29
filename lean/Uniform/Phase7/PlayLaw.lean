/-
Copyright (c) 2026 Marcos Cardozo, UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcos Cardozo, UNIFORM Contributors
-/
module

public import Uniform.CardozoAbsorbing2026
public import Uniform.Phase7.PathwiseSafePlay

/-!
# Phase 7 Top-Level Play-Law Theorems, True Paper Corollary 1 (`TwoForms`), and Semantic Bridge

Assembles the main results of Phase 7 (`Uniform.Phase7.PlayLaw`):

1. **Cardozo (2026) True Paper Corollary 1 (`cardozo_corollary_one : CorollaryOne`)**:
   Proves `TwoForms g p r` for every finite `n`-player absorbing game `(g, p, r)` — embedding the
   anti-vacuity path-law existence/uniqueness witness `∀ σ : Plan A, ∃! μ, Law p σ μ` directly in
   the statement, establishing `MinmaxLimit g p r ℓ`, and fixing the equilibrium payoff `w` AND the
   alternative (`AbsorbingPlay g p r ℓ w ∨ SafePlay g p r ℓ w`, including the safe product `x`)
   *before* `∀ ε > 0`.
2. **Cardozo (2026) Pathwise Theorem 1 (`cardozo_theorem_one : TheoremOne`)**:
   Proves `PathwiseUniform g p r` (expected finite-horizon Cesàro bounds for all `T ≥ T₀` AND
   expected pathwise `liminf` / `limsup` bounds under all consistent laws `Law p σ μ` and
   `Law p (Function.update σ i τ) ν`).
3. **General Stochastic Absorbing Game Exports & Semantic Bridge to `IsUniformEquilibriumPayoff`**:
   Projects any `(G : Uniform.MathEconLib991.Game A, s₀ : S, hAbs : IsAbsorbingGame G s₀)` to its
   canonical `AbsGame (A s₀)`, exports `exists_twoForms_of_isAbsorbingGame` and
   `exists_pathwiseUniform_of_isAbsorbingGame`, and proves
   `isUniformEquilibriumPayoff_of_pathwiseAchieves` / `isUniformEquilibriumPayoff_of_twoForms`
   establishing that every pathwise uniform equilibrium payoff `w` automatically satisfies
   UNIFORM's joint Cesàro + normalized discounted
   `G.IsUniformEquilibriumPayoff (extendPayoff G s₀ w)` across all states `s : S`.

Modification Notice (Apache License 2.0, Section 4(b)):
Adapted from `Absorbing/Paper.lean` and `Direct/{Statement,SafePlay,TreePlay,Public}.lean` in
Marcos Cardozo's `mhcardozo/absorbing-games-lean` (commit
`a24927e68daff38252fcc16ad356d080651eff94`, Apache-2.0), modified by UNIFORM Contributors for
Lean 4.36.0 (`module`, `autoImplicit = false`), Mathlib v4.36.0, and integration with
`Uniform.CardozoAbsorbing2026` and `Uniform.MathEconLib991.Game`. See `NOTICE`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

@[expose] public section

namespace Uniform.Phase7

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal
open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

/-! ## 1. Connecting `HasLimitingMinmax` to Public `MinmaxLimit` -/

namespace AbsGame

section Assembly

variable {I : Type} [Fintype I] [Nonempty I]
variable {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
variable (G : AbsGame A)

private lemma continuous_finset_sum_pi {ι : Type} (s : Finset ι)
    (F : ι → ((j : I) → A j → ℝ) → ℝ)
    (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous fun y => ∑ k ∈ s, F k y := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hF k (Finset.mem_insert_self k s)).add
      (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))

private lemma continuous_finset_prod_pi {ι : Type} (s : Finset ι)
    (F : ι → ((j : I) → A j → ℝ) → ℝ)
    (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous fun y => ∏ k ∈ s, F k y := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    exact (hF k (Finset.mem_insert_self k s)).mul
      (ih fun m hm => hF m (Finset.mem_insert_of_mem hm))

private lemma continuous_soloLinear (i : I) (d : A i) (f : Action A → ℝ) :
    Continuous fun y : (j : I) → A j → ℝ =>
      ∑ b : Action A,
        ((if b i = d then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase i, y k (b k)) * f b := by
  refine continuous_finset_sum_pi Finset.univ _ fun b _ => ?_
  refine (continuous_const.mul (continuous_finset_prod_pi (Finset.univ.erase i)
    (fun k y => y k (b k)) fun k _ => ?_)).mul continuous_const
  exact (continuous_apply (b k)).comp (continuous_apply k)

private lemma soloMove_expect_eq_soloLinear (x : ProductLaw A) (i : I) (d : A i)
    (f : Action A → ℝ) :
    productMean (soloMove x i d) f =
      ∑ b : Action A,
        ((if b i = d then (1 : ℝ) else 0) *
          ∏ k ∈ Finset.univ.erase i, (x k).pmf (b k)) * f b := by
  unfold productMean soloMove
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp only [Function.update_self, FinDist.pure]
    by_cases hbd : b i = d
    · simp [hbd]
    · simp [hbd, Ne.symm hbd]
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma isCompact_simplexProd :
    IsCompact {y : (j : I) → A j → ℝ |
      (∀ j a, 0 ≤ y j a) ∧ (∀ j, ∑ a : A j, y j a = 1)} := by
  let S := {y : (j : I) → A j → ℝ | (∀ j a, 0 ≤ y j a) ∧ (∀ j, ∑ a : A j, y j a = 1)}
  let Box : Set ((j : I) → A j → ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hBox : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hSub : S ⊆ Box := fun y hy j _ a _ =>
    ⟨hy.1 j a, by
      have hle := Finset.single_le_sum (fun b _ => hy.1 j b) (Finset.mem_univ a)
      linarith [hy.2 j]⟩
  have hClosed : IsClosed S := by
    have h1 : IsClosed {y : (j : I) → A j → ℝ | ∀ j a, 0 ≤ y j a} := by
      have heq : {y : (j : I) → A j → ℝ | ∀ j a, 0 ≤ y j a} =
          ⋂ j : I, ⋂ a : A j, {y | 0 ≤ y j a} := by ext y; simp
      rw [heq]
      exact isClosed_iInter fun j => isClosed_iInter fun a =>
        isClosed_le continuous_const ((continuous_apply a).comp (continuous_apply j))
    have h2 : IsClosed {y : (j : I) → A j → ℝ | ∀ j, ∑ a : A j, y j a = 1} := by
      have heq : {y : (j : I) → A j → ℝ | ∀ j, ∑ a : A j, y j a = 1} =
          ⋂ j : I, {y | ∑ a : A j, y j a = 1} := by ext y; simp
      rw [heq]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      exact continuous_finset_sum_pi Finset.univ (fun a y => y j a) fun a _ =>
        (continuous_apply a).comp (continuous_apply j)
    exact h1.inter h2
  exact hBox.of_isClosed_subset hClosed hSub

private lemma continuousOn_sup' {X α : Type} [TopologicalSpace X]
    {S : Set X} (s : Finset α) (hs : s.Nonempty) (F : α → X → ℝ)
    (hF : ∀ a ∈ s, ContinuousOn (F a) S) :
    ContinuousOn (fun x => s.sup' hs (fun a => F a x)) S := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hF a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hrew : (fun x => (Finset.cons a t hat).sup' ⟨a, Finset.mem_cons_self a t⟩
          (fun b => F b x)) =
        fun x => max (F a x) (t.sup' hne (fun b => F b x)) := by
      funext x
      exact Finset.sup'_cons hne _
    rw [hrew]
    exact (hF a (Finset.mem_cons_self a t)).sup
      (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))

/-- Convert `HasLimitingMinmax G.toStochasticGame none ℓ` to Cardozo's public `MinmaxLimit`. -/
theorem minmaxLimit_of_hasLimitingMinmax {ℓ : I → ℝ}
    (hl : HasLimitingMinmax G.toStochasticGame none ℓ) :
    MinmaxLimit G.g G.p G.r ℓ := by
  intro i
  let S : Set ((j : I) → A j → ℝ) :=
    {y | (∀ j a, 0 ≤ y j a) ∧ (∀ j, ∑ a : A j, y j a = 1)}
  have hS_comp : IsCompact S := isCompact_simplexProd
  let y0 : (j : I) → A j → ℝ := fun j => (FinDist.pure (Classical.arbitrary (A j))).pmf
  have hy0 : y0 ∈ S :=
    ⟨fun j a => (FinDist.pure _).nonneg a, fun j => (FinDist.pure _).sum_one⟩
  let numP (d : A i) (y : (j : I) → A j → ℝ) : ℝ :=
    ∑ b : Action A,
      ((if b i = d then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase i, y k (b k)) *
        (G.p b * G.r b i)
  let numG (d : A i) (y : (j : I) → A j → ℝ) : ℝ :=
    ∑ b : Action A,
      ((if b i = d then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase i, y k (b k)) * G.g b i
  let denP (d : A i) (y : (j : I) → A j → ℝ) : ℝ :=
    ∑ b : Action A,
      ((if b i = d then (1 : ℝ) else 0) * ∏ k ∈ Finset.univ.erase i, y k (b k)) * G.p b
  let rateFn (u : ℝ) (d : A i) (y : (j : I) → A j → ℝ) : ℝ :=
    (numP d y + u * numG d y) / (denP d y + u)
  let maxFn (u : ℝ) (y : (j : I) → A j → ℝ) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty (fun d => rateFn u d y)
  have hrate_eq (u : ℝ) (d : A i) (x : ProductLaw A) :
      rateFn u d (fun j => (x j).pmf) =
        discountedOdds G.g G.p G.r u i (soloMove x i d) := by
    unfold rateFn discountedOdds numP numG denP
    rw [← soloMove_expect_eq_soloLinear, ← soloMove_expect_eq_soloLinear,
      ← soloMove_expect_eq_soloLinear]
  have hmin_exists : ∀ u : ℝ, 0 < u →
      ∃ xStar : ProductLaw A, ∀ x : ProductLaw A,
        maxFn u (fun j => (xStar j).pmf) ≤ maxFn u (fun j => (x j).pmf) := by
    intro u hu
    have hcont : ContinuousOn (maxFn u) S := by
      refine continuousOn_sup' Finset.univ Finset.univ_nonempty _ fun d _ => ?_
      have hc1 : Continuous (fun y => numP d y + u * numG d y) :=
        (continuous_soloLinear i d _).add (continuous_const.mul (continuous_soloLinear i d _))
      have hc2 : Continuous (fun y => denP d y + u) :=
        (continuous_soloLinear i d _).add continuous_const
      refine hc1.continuousOn.div hc2.continuousOn fun y hy => ?_
      let xY : ProductLaw A := fun j => ⟨y j, hy.1 j, hy.2 j⟩
      have hden : denP d y = G.q (soloMove xY i d) := by
        unfold AbsGame.q productMean denP
        exact (soloMove_expect_eq_soloLinear xY i d G.p).symm
      have hpos : 0 < denP d y + u := by
        rw [hden]
        exact add_pos_of_nonneg_of_pos (G.q_nonneg _) hu
      exact hpos.ne'
    obtain ⟨yStar, hyStar, hmin⟩ := hS_comp.exists_isMinOn ⟨y0, hy0⟩ hcont
    let xStar : ProductLaw A := fun j => ⟨yStar j, hyStar.1 j, hyStar.2 j⟩
    refine ⟨xStar, fun x => ?_⟩
    have hxMem : (fun j => (x j).pmf) ∈ S :=
      ⟨fun j a => (x j).nonneg a, fun j => (x j).sum_one⟩
    exact hmin hxMem
  let v : ℝ → ℝ := fun u =>
    if hu : 0 < u then maxFn u (fun j => ((hmin_exists u hu).choose j).pmf) else ℓ i
  refine ⟨v, ?_, fun u hu => ?_⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨u₁, hu₁, hup⟩ := (hl i).2.1 ε hε
    obtain ⟨u₂, hu₂, hlo⟩ := (hl i).2.2 (ℓ i - ε / 2) (by linarith)
    refine ⟨min u₁ u₂, lt_min hu₁ hu₂, fun u hu_pos hdist => ?_⟩
    have hu0 : 0 < u := hu_pos
    have hu_lt : u < min u₁ u₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu0] at hdist
      exact hdist
    have hv_def : v u = maxFn u (fun j => ((hmin_exists u hu0).choose j).pmf) :=
      dite_eq_left hu0
    let xStar := (hmin_exists u hu0).choose
    have hxStar_min := (hmin_exists u hu0).choose_spec
    -- Upper bound `v u ≤ ℓ i + ε / 2`.
    obtain ⟨xU, hxU⟩ := hup u hu0 (hu_lt.le.trans (min_le_left _ _))
    have hv_ub : v u ≤ ℓ i + ε / 2 := by
      rw [hv_def]
      refine (hxStar_min xU).trans ?_
      refine Finset.sup'_le Finset.univ_nonempty _ fun d _ => ?_
      rw [hrate_eq]
      have hd := hxU d
      rw [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean, G.score_eq] at hd
      unfold discountedOdds
      have hqu : 0 < productMean (soloMove xU i d) G.p + u :=
        add_pos_of_nonneg_of_pos (G.q_nonneg _) hu0
      rw [div_le_iff₀ hqu]
      unfold paid live q at hd
      nlinarith [mul_pos hε hu0]
    -- Lower bound `ℓ i - ε / 2 ≤ v u`.
    obtain ⟨dL, hdL⟩ := hlo u hu0.le (hu_lt.le.trans (min_le_right _ _)) xStar
    have hv_lb : ℓ i - ε / 2 ≤ v u := by
      rw [hv_def]
      refine le_trans ?_ (Finset.le_sup' (f := fun d => rateFn u d (fun j => (xStar j).pmf))
        (Finset.mem_univ dL))
      rw [hrate_eq]
      rw [G.toStochasticGame_soloScore, G.toStochasticGame_soloLiveMean, G.score_eq] at hdL
      unfold discountedOdds
      have hqu : 0 < productMean (soloMove xStar i dL) G.p + u :=
        add_pos_of_nonneg_of_pos (G.q_nonneg _) hu0
      rw [le_div_iff₀ hqu]
      unfold paid live q at hdL
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hv_def : v u = maxFn u (fun j => ((hmin_exists u hu).choose j).pmf) :=
      dite_eq_left hu
    let xStar := (hmin_exists u hu).choose
    have hxStar_min := (hmin_exists u hu).choose_spec
    constructor
    · refine ⟨xStar, fun d => ?_⟩
      rw [hv_def, ← hrate_eq]
      exact Finset.le_sup' (f := fun d' => rateFn u d' (fun j => (xStar j).pmf))
        (Finset.mem_univ d)
    · intro x
      obtain ⟨d, _, hd_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun d' : A i => rateFn u d' (fun j => (x j).pmf))
      refine ⟨d, ?_⟩
      rw [hv_def, ← hrate_eq, ← hd_eq]
      exact hxStar_min x

/-! ## 2. Vanishing-Tree Branch (`AbsorbingPlay`) and Safe-Product Branch (`SafePlay`) -/

private lemma tree_evaluate_compliance_le_best (ℓ : I → ℝ) :
    ∀ (T : Tree (StochActions A) none) (i : I),
      (T.evaluate G.toStochasticGame none ℓ).1 i ≤
        (T.evaluate G.toStochasticGame none ℓ).2.1 i
  | .leaf, _ => le_rfl
  | .node x f, i => by
    simp only [Tree.evaluate]
    have hcond := FinDist.expect_productD_update x i (x i) (fun a =>
      exitReward G.toStochasticGame none i a +
        stayProb G.toStochasticGame none a *
          (f a |>.evaluate G.toStochasticGame none ℓ).1 i)
    rw [Function.update_eq_self] at hcond
    rw [hcond]
    refine (x i).expect_le_const fun d => ?_
    have hmono : (FinDist.productD (Function.update x i (FinDist.pure d))).expect
        (fun a => exitReward G.toStochasticGame none i a +
          stayProb G.toStochasticGame none a *
            (f a |>.evaluate G.toStochasticGame none ℓ).1 i) ≤
        (FinDist.productD (soloRow x i d)).expect
        (fun a => exitReward G.toStochasticGame none i a +
          stayProb G.toStochasticGame none a *
            (f a |>.evaluate G.toStochasticGame none ℓ).2.1 i) := by
      have hrow : Function.update x i (FinDist.pure d) =
          soloRow (A := StochActions A) (s₀ := none) x i d := by
        unfold soloRow; congr 2
      rw [hrow]
      refine FinDist.expect_mono _ fun a => ?_
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (tree_evaluate_compliance_le_best ℓ (f a) i) (sub_nonneg.mpr (G.prob a).2))
    exact hmono.trans (Finset.le_sup'
      (f := fun d' : A i => (FinDist.productD (soloRow x i d')).expect fun a =>
        exitReward G.toStochasticGame none i a +
          stayProb G.toStochasticGame none a *
            (f a |>.evaluate G.toStochasticGame none ℓ).2.1 i)
      (Finset.mem_univ d))

private lemma scale_tree_evaluate {c : ℝ} (pc : 0 < c) (ℓ : I → ℝ) :
    ∀ T : Tree (StochActions A) none,
      T.evaluate (G.scale c).toStochasticGame none (fun i => c * ℓ i) =
        (fun i => c * (T.evaluate G.toStochasticGame none ℓ).1 i,
         fun i => c * (T.evaluate G.toStochasticGame none ℓ).2.1 i,
         (T.evaluate G.toStochasticGame none ℓ).2.2)
  | .leaf => rfl
  | .node x f => by
    simp only [Tree.evaluate]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · dsimp only
      rw [← FinDist.expect_mul_const]
      refine FinDist.expect_congr _ fun a => ?_
      rw [(G.scale c).toStochasticGame_exitReward, (G.scale c).toStochasticGame_stayProb,
        G.toStochasticGame_exitReward, G.toStochasticGame_stayProb,
        scale_tree_evaluate pc ℓ (f a)]
      dsimp only [scale]
      ring
    · dsimp only
      let g : A i → ℝ := fun d' =>
        (FinDist.productD (soloRow x i d')).expect fun a =>
          exitReward G.toStochasticGame none i a +
            stayProb G.toStochasticGame none a *
              ((f a).evaluate G.toStochasticGame none ℓ).2.1 i
      have hrow_mul (d : A i) :
          (FinDist.productD (soloRow x i d)).expect (fun a =>
            exitReward (G.scale c).toStochasticGame none i a +
              stayProb (G.scale c).toStochasticGame none a *
                ((f a).evaluate (G.scale c).toStochasticGame none (fun j => c * ℓ j)).2.1 i) =
          c * g d := by
        rw [← FinDist.expect_mul_const]
        refine FinDist.expect_congr _ fun a => ?_
        rw [(G.scale c).toStochasticGame_exitReward, (G.scale c).toStochasticGame_stayProb,
          G.toStochasticGame_exitReward, G.toStochasticGame_stayProb,
          scale_tree_evaluate pc ℓ (f a)]
        dsimp only [scale]
        ring
      simp_rw [hrow_mul]
      change Finset.univ.sup' Finset.univ_nonempty (fun d' => c * g d') =
        c * Finset.univ.sup' Finset.univ_nonempty g
      apply le_antisymm
      · refine Finset.sup'_le Finset.univ_nonempty _ fun d hd =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' g hd) pc.le
      · obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
        rw [hmax]
        exact Finset.le_sup' (fun d' => c * g d') hd
    · dsimp only
      refine FinDist.expect_congr _ fun a => ?_
      rw [(G.scale c).toStochasticGame_stayProb, G.toStochasticGame_stayProb,
        scale_tree_evaluate pc ℓ (f a)]
      rfl

theorem absorbingPlay_of_vanishingTreeError {ℓ : I → ℝ}
    (hl : HasLimitingMinmax G.toStochasticGame none ℓ)
    (hvan : HasVanishingTreeError G.toStochasticGame none ℓ) :
    ∃ w : I → ℝ, AbsorbingPlay G.g G.p G.r ℓ w := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m, 0 < δ m := fun m => by unfold δ; positivity
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose dSeq rowSeq hstay hgap using fun m => hvan (δ m) (hδ_pos m)
  let Tseq : ℕ → Tree (StochActions A) none :=
    fun m => Tree.ofRow (rowSeq m) (dSeq m) []
  have heval_eq : ∀ m, (Tseq m).evaluate G.toStochasticGame none ℓ =
      (fun i => treePayoff G.toStochasticGame none (rowSeq m) ℓ i (dSeq m) [],
       fun i => treeBestResp G.toStochasticGame none (rowSeq m) ℓ i (dSeq m) [],
       treeStayProb G.toStochasticGame none (rowSeq m) (dSeq m) []) :=
    fun m => Tree.ofRow_evaluate G.toStochasticGame none (rowSeq m) ℓ (dSeq m) []
  let B : ℝ := G.toStochasticGame.payoffBound
  let Box : Set (I → ℝ) := Set.univ.pi fun _ => Set.Icc (-B) B
  have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  let uSeq : ℕ → I → ℝ := fun m => (Tseq m).evaluate G.toStochasticGame none ℓ |>.1
  have huMem : ∀ m, uSeq m ∈ Box := by
    intro m i _
    have habs : |uSeq m i| ≤ B := by
      dsimp only [uSeq]
      rw [heval_eq m]
      exact abs_treePayoff_le G.toStochasticGame none (rowSeq m) (hl i).1 (dSeq m) []
    exact abs_le.mp habs
  obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hBox.tendsto_subseq huMem
  let Tsub : ℕ → Tree (StochActions A) none := fun k => Tseq (φ k)
  have hδ_sub : Tendsto (δ ∘ φ) atTop (𝓝 0) :=
    hδ_tend.comp hφ_mono.tendsto_atTop
  have hZ_tend : Tendsto (fun k => (Tsub k).evaluate G.toStochasticGame none ℓ |>.2.1)
      atTop (𝓝 w) := by
    rw [tendsto_pi_nhds]
    intro i
    have hu_i : Tendsto (fun k => uSeq (φ k) i) atTop (𝓝 (w i)) :=
      tendsto_pi_nhds.mp hφ_tend i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu_i
      (by simpa only [add_zero] using hu_i.add hδ_sub)
      (fun k => tree_evaluate_compliance_le_best G ℓ (Tsub k) i) fun k => ?_
    have hg := hgap (φ k) i
    dsimp only [Tsub, uSeq, Function.comp_apply]
    rw [heval_eq (φ k)]
    dsimp only
    linarith
  have hb_tend : Tendsto (fun k => (Tsub k).evaluate G.toStochasticGame none ℓ |>.2.2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ_sub
      (fun k => ?_) (fun k => ?_)
    · dsimp only [Tsub]; rw [heval_eq (φ k)]
      exact treeStayProb_nonneg G.toStochasticGame none (rowSeq (φ k)) (dSeq (φ k)) []
    · dsimp only [Tsub, Function.comp_apply]; rw [heval_eq (φ k)]
      exact hstay (φ k)
  have hfull_tend : Tendsto (fun k => (Tsub k).evaluate G.toStochasticGame none ℓ)
      atTop (𝓝 (w, w, (0 : ℝ))) :=
    hφ_tend.prodMk_nhds (hZ_tend.prodMk_nhds hb_tend)
  refine ⟨w, ⟨fun k => toTrial (Tsub k), ?_⟩, fun ε hε => ?_⟩
  · simp_rw [G.toTrial_evaluate ℓ]
    exact hfull_tend
  · obtain ⟨c, pc, norm⟩ := G.normalize
    have hmp_c : (G.scale c).HasMinmaxPair (fun i => c * ℓ i) :=
      G.scale_hasMinmaxPair pc (G.hasMinmaxPair_of_hasLimitingMinmax hl)
    have hscale_tend : Tendsto
        (fun k => (Tsub k).evaluate (G.scale c).toStochasticGame none (fun i => c * ℓ i))
        atTop (𝓝 (fun i => c * w i, fun i => c * w i, (0 : ℝ))) := by
      simp_rw [G.scale_tree_evaluate pc ℓ]
      have hc1 : Tendsto (fun k i => c * ((Tsub k).evaluate G.toStochasticGame none ℓ).1 i)
          atTop (𝓝 fun i => c * w i) :=
        tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hφ_tend i).const_mul c
      have hc2 : Tendsto (fun k i => c * ((Tsub k).evaluate G.toStochasticGame none ℓ).2.1 i)
          atTop (𝓝 fun i => c * w i) :=
        tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hZ_tend i).const_mul c
      exact hc1.prodMk_nhds (hc2.prodMk_nhds hb_tend)
    obtain ⟨ρ, hatt, n, hn_pos, hsurv⟩ := (G.scale c).absorbs_of_tree_seq norm hmp_c Tsub
      hscale_tend (lt_min hε (mul_pos pc hε))
    have hatt_orig : G.Attains w ε ρ := by
      have h0 := G.unscale_attains pc (min_le_right ε (c * ε)) hatt
      have hdiv : (fun i => c * w i / c) = w :=
        funext fun i => mul_div_cancel_left₀ (w i) pc.ne'
      rwa [hdiv] at h0
    refine ⟨readPlan ρ, G.transfer_attains hatt_orig, n, hn_pos, fun μ hμ => ?_⟩
    have : IsProbabilityMeasure μ := hμ.1
    rw [hμ.unique (G.law (readPlan ρ)), probReal_compl_eq_one_sub (survives_measurable n)]
    have hsurv' : G.probPlay ρ (Survives A n) ≤ ε := by
      rw [G.survival_law ρ n, ← G.survival_scale c ρ n]
      exact hsurv.trans (min_le_left ε (c * ε))
    exact sub_le_sub_left hsurv' 1

theorem safePlay_of_not_vanishingTreeError {ℓ : I → ℝ}
    (hl : HasLimitingMinmax G.toStochasticGame none ℓ)
    (hnot : ¬ HasVanishingTreeError G.toStochasticGame none ℓ) :
    ∃ w : I → ℝ, SafePlay G.g G.p G.r ℓ w := by
  have hS : SafeProductProposition G.toStochasticGame none ℓ :=
    exists_safeProductProposition_of_not_vanishingTreeError G.toStochasticGame none
      G.isAbsorbingGame_toStochasticGame ℓ hl hnot
  obtain ⟨x, hxSafe, hxProt, hxRec⟩ := exists_safe_play_of_safeProductProposition hS
  have hq0 : G.q x = 0 := by
    rw [← G.toStochasticGame_hazard]
    exact hxSafe
  have hBelow : ∀ i : I, G.Below x i (ℓ i) := by
    intro i a
    by_cases hhaz : 0 < soloHazard G.toStochasticGame none x i a
    · have hle := hxRec i a hhaz
      rwa [G.toStochasticGame_soloScore] at hle
    · have hq_solo : G.q (soloMove x i a) = 0 := by
        have h1 : soloHazard G.toStochasticGame none x i a = G.q (soloMove x i a) := by
          unfold soloHazard
          have hrow : soloRow (A := StochActions A) (s₀ := none) x i a = soloMove x i a := by
            unfold soloRow soloMove; congr 2
          rw [hrow, G.toStochasticGame_hazard]
        exact le_antisymm (h1 ▸ not_lt.mp hhaz) (G.q_nonneg _)
      have hsc0 : G.score (soloMove x i a) i (ℓ i) = 0 := by
        refine (productMean_congr_support (soloMove x i a) fun b hb => ?_).trans
          (productMean_const _ 0)
        have hp0 := finDist_zero_support (FinDist.productD (soloMove x i a))
          (fun c => (G.prob c).1) hq_solo hb
        rw [hp0, zero_mul]
      linarith
  have hProtScore : ∀ (i j : I), j ≠ i → ∀ c : A j,
      0 ≤ G.score (soloMove x j c) i (ℓ i) := by
    intro i j hji c
    have hp := (hxProt i).2 j hji c
    have hrow : soloRow (A := StochActions A) (s₀ := none) x j c = soloMove x j c := by
      unfold soloRow soloMove; congr 2
    rw [hrow] at hp
    refine hp.trans_eq ?_
    unfold score productMean FinDist.expect FinDist.productD
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [G.toStochasticGame_exitReward, G.toStochasticGame_exitProb]
    ring
  have hSafeProd : SafeProduct G.g G.p G.r ℓ (G.live x) x := by
    refine ⟨hq0, fun i => ⟨rfl, ?_⟩, fun j d => ?_⟩
    · have hm := (hxProt i).1
      rwa [G.toStochasticGame_liveMean] at hm
    · dsimp only
      intro hy_pos
      let y : ProductLaw A := Function.update x j d
      change 0 < G.q y at hy_pos
      constructor
      · have hsc : G.score y j (ℓ j) ≤ 0 := by
          unfold score
          rw [productMean_update]
          exact d.expect_le_const fun a => hBelow j a
        rw [G.score_eq] at hsc
        unfold paid at hsc
        exact (div_le_iff₀ hy_pos).mpr (by linarith)
      · intro i hij
        have hsc : 0 ≤ G.score y i (ℓ i) := by
          unfold score
          rw [productMean_update]
          exact Finset.sum_nonneg fun c _ => mul_nonneg (d.nonneg c) (hProtScore i j hij.symm c)
        rw [G.score_eq] at hsc
        unfold paid at hsc
        exact (le_div_iff₀ hy_pos).mpr (by linarith)
  refine ⟨G.live x, x, hSafeProd, fun ε hε => ?_⟩
  obtain ⟨c, pc, norm⟩ := G.normalize
  have hmp_c : (G.scale c).HasMinmaxPair (fun i => c * ℓ i) :=
    G.scale_hasMinmaxPair pc (G.hasMinmaxPair_of_hasLimitingMinmax hl)
  have hsafe_c : (G.scale c).SafeForPlay x (fun i => c * ℓ i) := by
    refine ⟨hq0, fun i => ⟨fun d => ?_, ?_⟩⟩
    · have hsc : (G.scale c).score (soloMove x i d) i (c * ℓ i) =
          c * G.score (soloMove x i d) i (ℓ i) := by
        unfold score scale
        rw [← productMean_mul_const]
        exact productMean_congr_support _ fun b _ => by ring
      rw [hsc]
      exact mul_nonpos_of_nonneg_of_nonpos pc.le (hBelow i d)
    · have hlv : (G.scale c).live x i = c * G.live x i := by
        unfold live scale; rw [productMean_mul_const]
      rw [hlv]
      have hm := (hxProt i).1
      rw [G.toStochasticGame_liveMean] at hm
      exact mul_le_mul_of_nonneg_left hm pc.le
  obtain ⟨α, N, U, pa, pn, hatt, htiny⟩ :=
    (G.scale c).safe_play norm hmp_c hsafe_c (lt_min hε (mul_pos pc hε))
  have hatt_orig : G.Attains (G.live x) ε (((G.scale c).sentinel x α N U).use fresh) := by
    have h0 := G.unscale_attains pc (min_le_right ε (c * ε)) hatt
    have hdiv : (fun i => (G.scale c).live x i / c) = G.live x := by
      funext i
      have hlv : (G.scale c).live x i = c * G.live x i := by
        unfold live scale; rw [productMean_mul_const]
      rw [hlv, mul_div_cancel_left₀ _ pc.ne']
    rwa [hdiv] at h0
  let σ : Plan A := readPlan (((G.scale c).sentinel x α N U).use fresh)
  have hinit : dilate c ((0, 0) : Running I) = (fresh : Clock I) := by
    ext <;> simp [dilate, fresh]
  refine ⟨σ, α / c, N, div_pos pa pc, pn, G.transfer_attains hatt_orig, ?_, ?_⟩
  · intro h hpass i
    have hr := G.read_safe pc x α N U (0, 0) h hpass i
    rwa [hinit] at hr
  · intro μ hμ
    have heq (j : ℕ) :
        Quiet G.g x (α / c) N j = (G.scale c).clearSet x α N fresh j := by
      ext z
      have ha := G.clear_public pc x α N (0, 0) z j
      rw [hinit] at ha
      exact ha.symm
    simp_rw [heq]
    exact (G.scale c).clear_forever x α N hq0 U
      (htiny.trans (min_le_left ε (c * ε))) hμ

/-- `TwoForms` holds for `G : AbsGame A`. -/
theorem twoForms : TwoForms G.g G.p G.r := by
  obtain ⟨ℓ, hl⟩ :=
    Uniform.CardozoAbsorbing2026.exists_limiting_minmax G.toStochasticGame none
      G.isAbsorbingGame_toStochasticGame
  have hmin : MinmaxLimit G.g G.p G.r ℓ := G.minmaxLimit_of_hasLimitingMinmax hl
  by_cases hvan : HasVanishingTreeError G.toStochasticGame none ℓ
  · obtain ⟨w, habs⟩ := G.absorbingPlay_of_vanishingTreeError hl hvan
    exact ⟨G.unique_law, ℓ, w, hmin, Or.inl habs⟩
  · obtain ⟨w, hsafe⟩ := G.safePlay_of_not_vanishingTreeError hl hvan
    exact ⟨G.unique_law, ℓ, w, hmin, Or.inr hsafe⟩

end Assembly

end AbsGame

/-! ## 3. Top-Level Cardozo (2026) Corollary 1 (`TwoForms`) and Theorem 1 (`PathwiseUniform`) -/

/-- **Cardozo (2026) True Paper Corollary 1 (`cardozo_corollary_one`):**
Every finite `n`-player absorbing game `(g, p, r)` satisfies `TwoForms g p r`, fixing the unique
public path law `∀ σ, ∃! μ, Law p σ μ`, the limiting discounted minmax vector `ℓ`, the equilibrium
payoff vector `w`, AND the alternative (`AbsorbingPlay` vs. `SafePlay` with its safe product `x`)
*before* `∀ ε > 0`. -/
theorem cardozo_corollary_one : CorollaryOne := by
  intro I _ _ A _ _ g p r hp
  let G : AbsGame A := ⟨g, p, r, hp⟩
  exact G.twoForms

/-- **Cardozo (2026) Pathwise Theorem 1 (`cardozo_theorem_one`):**
Every finite `n`-player absorbing game `(g, p, r)` possesses a pathwise uniform equilibrium payoff
(`PathwiseUniform g p r`, including `∀ σ, ∃! μ, Law p σ μ` and both finite-horizon Cesàro and
expected pathwise `liminf` / `limsup` guarantees). -/
theorem cardozo_theorem_one : TheoremOne := by
  intro I _ _ A _ _ g p r hp
  exact (cardozo_corollary_one g p r hp).pathwiseUniform

/-! ## 4. General Absorbing `Game` Projection and Semantic Bridge to `IsUniformEquilibriumPayoff` -/

section StochasticBridge

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Canonical projection of any finite stochastic game `(G, s₀)` onto an `AbsGame (A s₀)` at the
live state `s₀`. -/
noncomputable def AbsGame.ofStochasticGame (G : Game A) (s₀ : S) : AbsGame (A s₀) where
  g a i := (G.stageGame s₀).payoff i a
  p a := exitProb G s₀ a
  r a i := if exitProb G s₀ a = 0 then 0 else exitReward G s₀ i a / exitProb G s₀ a
  prob a := ⟨exitProb_nonneg G s₀ a, exitProb_le_one G s₀ a⟩

theorem AbsGame.ofStochasticGame_mul_r (G : Game A) (s₀ : S)
    (a : JointAction A s₀) (i : I) :
    (AbsGame.ofStochasticGame G s₀).p a * (AbsGame.ofStochasticGame G s₀).r a i =
      exitReward G s₀ i a := by
  dsimp only [AbsGame.ofStochasticGame]
  by_cases hp0 : exitProb G s₀ a = 0
  · simp only [hp0, ↓reduceIte, mul_zero]
    have hle := abs_exitReward_le_exitProb_mul_payoffBound G s₀ i a
    rw [hp0, zero_mul] at hle
    exact (abs_nonpos_iff.mp hle).symm
  · simp only [hp0, ↓reduceIte]
    exact mul_div_cancel₀ _ hp0

/-- Every finite absorbing stochastic game `(G, s₀)` satisfies `TwoForms` on its projected
absorbing table `AbsGame.ofStochasticGame G s₀`. -/
theorem exists_twoForms_of_isAbsorbingGame [Nonempty I]
    (G : Game A) (s₀ : S) (_hAbs : IsAbsorbingGame G s₀) :
    let H := AbsGame.ofStochasticGame G s₀
    TwoForms H.g H.p H.r :=
  (AbsGame.ofStochasticGame G s₀).twoForms

/-- Every finite absorbing stochastic game `(G, s₀)` satisfies `PathwiseUniform` on its projected
absorbing table `AbsGame.ofStochasticGame G s₀`. -/
theorem exists_pathwiseUniform_of_isAbsorbingGame [Nonempty I]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    let H := AbsGame.ofStochasticGame G s₀
    PathwiseUniform H.g H.p H.r :=
  (exists_twoForms_of_isAbsorbingGame G s₀ hAbs).pathwiseUniform

/-- Lift a list of live-state joint actions at `s₀` into a `History A`. -/
def liftLiveHist (s₀ : S) (l : List (Action (A s₀))) : History A :=
  l.map fun a => ⟨s₀, a⟩

/-- Extract the leading sequence of live-state actions at `s₀` from a `History A`. -/
def extractLiveActions (s₀ : S) : History A → List (Action (A s₀))
  | [] => []
  | ⟨s, a⟩ :: rest =>
    if hs : s = s₀ then (hs ▸ a) :: extractLiveActions s₀ rest else []

private lemma extractLiveActions_liftLiveHist (s₀ : S) :
    ∀ l : List (Action (A s₀)), extractLiveActions s₀ (liftLiveHist s₀ l) = l
  | [] => rfl
  | a :: rest => by
    simp only [liftLiveHist, List.map_cons, extractLiveActions, ↓reduceDIte]
    exact congrArg (a :: ·) (extractLiveActions_liftLiveHist s₀ rest)

/-- Embed an `AbsProfile (A s₀)` as a behavioral `Profile A` on `G : Game A`. -/
noncomputable def absProfileToGame (s₀ : S) (ρ : AbsProfile (A s₀)) : Profile A :=
  fun j h s =>
    if hs : s = s₀ then hs ▸ ρ j (extractLiveActions s₀ h)
    else FinDist.pure (Classical.arbitrary (A s j))

/-- Restrict a behavioral `Strategy A i` on `G` to pure-`s₀` public histories as a chronological
`Behavior (A s₀) i`. -/
noncomputable def restrictToBehavior (s₀ : S) {i : I} (τ' : Strategy A i) :
    Behavior (A s₀) i :=
  fun h => τ' (liftLiveHist s₀ h.reverse) s₀

private lemma stage_eq_ofStochasticGame_stage {G : Game A} {s₀ : S}
    (hAbs : IsAbsorbingGame G s₀) (i : I) :
    ∀ (t : ℕ) (σ' : Profile A) (l : List (Action (A s₀))) (ρ : AbsProfile (A s₀)),
      (∀ (j : I) (m : List (Action (A s₀))), σ' j (liftLiveHist s₀ (m ++ l)) s₀ = ρ j m) →
      G.stage σ' i t (liftLiveHist s₀ l) s₀ =
        (AbsGame.ofStochasticGame G s₀).stage i ρ t
  | 0, σ', l, ρ, hinv => by
    have hlaw : jointLaw σ' (liftLiveHist s₀ l) s₀ = FinDist.productD (absRow ρ) := by
      unfold jointLaw absRow
      congr 1
      funext j
      simpa using hinv j []
    unfold Game.stage AbsGame.stage
    rw [hlaw]
    unfold FinDist.expect FinDist.productD absRow AbsGame.ofStochasticGame
    exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun a _ => rfl
  | n + 1, σ', l, ρ, hinv => by
    have hlaw : jointLaw σ' (liftLiveHist s₀ l) s₀ = FinDist.productD (absRow ρ) := by
      unfold jointLaw absRow
      congr 1
      funext j
      simpa using hinv j []
    rw [Game.stage_succ, hlaw, AbsGame.stage]
    unfold FinDist.expect FinDist.productD absRow
    refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun a _ => ?_
    congr 1
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
    have hcons : (⟨s₀, a⟩ :: liftLiveHist s₀ l) = liftLiveHist s₀ (a :: l) := rfl
    have hlive : (G.transition s₀ a).pmf s₀ *
        G.stage σ' i n (⟨s₀, a⟩ :: liftLiveHist s₀ l) s₀ =
        (1 - (AbsGame.ofStochasticGame G s₀).p a) *
          (AbsGame.ofStochasticGame G s₀).stage i (absAfter ρ a) n := by
      have hp : (G.transition s₀ a).pmf s₀ = 1 - (AbsGame.ofStochasticGame G s₀).p a := by
        dsimp only [AbsGame.ofStochasticGame, exitProb, stayProb]
        ring
      rw [hp, hcons, stage_eq_ofStochasticGame_stage hAbs i n σ' (a :: l) (absAfter ρ a)]
      intro j m
      have happ : m ++ (a :: l) = (m ++ [a]) ++ l := by simp
      rw [happ]
      exact hinv j (m ++ [a])
    have habs_sum : (∑ s' ∈ Finset.univ.erase s₀,
        (G.transition s₀ a).pmf s' * G.stage σ' i n (⟨s₀, a⟩ :: liftLiveHist s₀ l) s') =
        (AbsGame.ofStochasticGame G s₀).p a *
          (AbsGame.ofStochasticGame G s₀).r a i := by
      rw [AbsGame.ofStochasticGame_mul_r]
      unfold exitReward
      refine Finset.sum_congr rfl fun s' hs' => ?_
      rw [stage_eq_absorbingPayoff_of_ne hAbs σ' i n _ (Finset.ne_of_mem_erase hs')]
    rw [hlive, habs_sum]

/-- **Semantic Bridge (`isUniformEquilibriumPayoff_of_pathwiseAchieves`):**
Any live-state payoff vector `w : I → ℝ` witnessing the pathwise play-law `Achieves` condition on
`H := AbsGame.ofStochasticGame G s₀` automatically satisfies UNIFORM's joint finite-horizon Cesàro
AND normalized discounted `G.IsUniformEquilibriumPayoff (extendPayoff G s₀ w)` across all states
`s : S`. Notice how `H.law` supplies the non-vacuous probability laws `μ` and `ν` required to
instantiate `Achieves`. -/
theorem isUniformEquilibriumPayoff_of_pathwiseAchieves
    {G : Game A} {s₀ : S} (hAbs : IsAbsorbingGame G s₀) {w : I → ℝ}
    (hw : ∀ ε : ℝ, 0 < ε →
      ∃ σ : Plan (A s₀),
        Achieves (AbsGame.ofStochasticGame G s₀).g (AbsGame.ofStochasticGame G s₀).p
          (AbsGame.ofStochasticGame G s₀).r w ε σ) :
    G.IsUniformEquilibriumPayoff (extendPayoff G s₀ w) := by
  rw [isUniformEquilibriumPayoff_extend_iff hAbs]
  intro ε hε
  let H := AbsGame.ofStochasticGame G s₀
  obtain ⟨σ, T₀, hT₀, hach⟩ := hw (ε / 2) (half_pos hε)
  let σ' : Profile A := absProfileToGame s₀ (internal σ)
  refine ⟨σ', T₀, hT₀, fun T hT i => ?_⟩
  have hstream_base : ∀ t : ℕ, G.stream s₀ σ' i t = H.stage i (internal σ) t := by
    intro t
    refine stage_eq_ofStochasticGame_stage hAbs i t σ' [] (internal σ) fun j m => ?_
    simp [σ', absProfileToGame, extractLiveActions_liftLiveHist]
  have havg_base : average (G.stream s₀ σ' i) T = H.expected i (internal σ) T := by
    rw [H.finite_formula]
    unfold average
    simp_rw [hstream_base]
  have hupd_eq : ∀ (τ : Behavior (A s₀) i),
      (@Function.update I (Behavior (A s₀))
        (fun a b => Classical.propDecidable (a = b)) σ i τ) =
        Function.update σ i τ := by
    intro τ
    funext k
    by_cases hk : k = i
    · subst hk
      simp [Function.update]
    · simp [Function.update, hk]
  let τId : Behavior (A s₀) i := σ i
  have hlaw_id : Law H.p
      (@Function.update I (Behavior (A s₀))
        (fun a b => Classical.propDecidable (a = b)) σ i τId)
      (H.distribution σ) := by
    rw [hupd_eq τId, Function.update_eq_self]
    exact H.law σ
  have hbounds_base := hach i τId T hT (H.distribution σ) (H.distribution σ) (H.law σ) hlaw_id
  obtain ⟨c_base, _, _⟩ := H.law_integrals (H.law σ) i T
  have hbase_lo : w i - ε / 2 ≤ average (G.stream s₀ σ' i) T := by
    rw [havg_base, ← c_base]; exact hbounds_base.1
  have hbase_hi : average (G.stream s₀ σ' i) T ≤ w i + ε / 2 := by
    rw [havg_base, ← c_base]; exact hbounds_base.2.1
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · intro τ'
    let τ : Behavior (A s₀) i := restrictToBehavior s₀ τ'
    have hstream_dev : ∀ t : ℕ,
        G.stream s₀ (Function.update σ' i τ') i t =
          H.stage i (internal (Function.update σ i τ)) t := by
      intro t
      refine stage_eq_ofStochasticGame_stage hAbs i t (Function.update σ' i τ') []
        (internal (Function.update σ i τ)) fun j m => ?_
      rw [List.append_nil]
      by_cases hj : j = i
      · subst hj
        simp [internal_update, encode, τ, restrictToBehavior]
      · simp [Function.update_of_ne hj, internal_update, σ', absProfileToGame,
          extractLiveActions_liftLiveHist]
    have havg_dev :
        average (G.stream s₀ (Function.update σ' i τ') i) T =
          H.expected i (internal (Function.update σ i τ)) T := by
      rw [H.finite_formula]
      unfold average
      simp_rw [hstream_dev]
    have hlaw_dev : Law H.p
        (@Function.update I (Behavior (A s₀))
          (fun a b => Classical.propDecidable (a = b)) σ i τ)
        (H.distribution (Function.update σ i τ)) := by
      rw [hupd_eq τ]
      exact H.law (Function.update σ i τ)
    have hbounds := hach i τ T hT (H.distribution σ)
      (H.distribution (Function.update σ i τ)) (H.law σ) hlaw_dev
    obtain ⟨d_dev, _, _⟩ := H.law_integrals (H.law (Function.update σ i τ)) i T
    have hdev_hi : average (G.stream s₀ (Function.update σ' i τ') i) T ≤ w i + ε / 2 := by
      rw [havg_dev, ← d_dev]; exact hbounds.2.1
    linarith

/-- Extracting `w` from `exists_twoForms_of_isAbsorbingGame` recovers a full statewise
`G.IsUniformEquilibriumPayoff (extendPayoff G s₀ w)` via the semantic bridge. -/
theorem exists_uniformEquilibrium_via_twoForms [Nonempty I]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    let H := AbsGame.ofStochasticGame G s₀
    ∃ ℓ w : I → ℝ,
      MinmaxLimit H.g H.p H.r ℓ ∧
      (AbsorbingPlay H.g H.p H.r ℓ w ∨ SafePlay H.g H.p H.r ℓ w) ∧
      G.IsUniformEquilibriumPayoff (extendPayoff G s₀ w) := by
  intro H
  obtain ⟨_, ℓ, w, hmin, halt⟩ := exists_twoForms_of_isAbsorbingGame G s₀ hAbs
  have hpu : PathwiseUniform H.g H.p H.r :=
    TwoForms.pathwiseUniform ⟨H.unique_law, ℓ, w, hmin, halt⟩
  refine ⟨ℓ, w, hmin, halt, isUniformEquilibriumPayoff_of_pathwiseAchieves hAbs fun ε hε => ?_⟩
  rcases halt with habs | ⟨x, _, hsafe⟩
  · obtain ⟨σ, hach, _⟩ := habs.2 ε hε
    exact ⟨σ, hach⟩
  · obtain ⟨σ, _, _, _, _, hach, _, _⟩ := hsafe ε hε
    exact ⟨σ, hach⟩

end StochasticBridge

end Uniform.Phase7
