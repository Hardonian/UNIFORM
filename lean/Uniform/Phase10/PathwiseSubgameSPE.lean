/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Uniform.Phase7.PlayLaw
public import Uniform.Phase9.PathwiseSPEHelpers

/-!
# P2 Pathwise Subgame Expectation Upgrade (`Uniform.Phase10.PathwiseSubgameSPE`)

Closes the Phase 9 open P2 subgoal by upgrading expected-Cesàro subgame `liminf`/`limsup`
bounds (`Uniform.Phase9.PathwiseSPEHelpers`) to **pathwise** expectations
`∫ x, liminf (playAverage ...) atTop ∂μ` and `∫ x, limsup (playAverage ...) atTop ∂μ` under
subgame conditional play-laws `Law p (shiftPlan σ h) μ` for arbitrary finite public histories `h`.

## Main Results (Complete Kernel Proofs, Standard Axioms Only)

1. **Subgame Conditional Play-Laws (`shiftBehavior`, `shiftPlan`, `unique_subgame_law`)**:
   Shifts any public-history profile `σ : Plan A` to the subgame after an arbitrary finite public
   history `h : List (Action A)`, proves `shiftPlan_update`, and proves existence & uniqueness of
   the subgame play-law `∃! μ, Law p (shiftPlan σ h) μ`.
2. **Explicit Boundedness, Measurability & Bochner Integrability**:
   Proves uniform `G.budget` bounds, measurability, and Bochner integrability for `playAverage`,
   `liminf playAverage`, and `limsup playAverage` under `Law G.p (shiftPlan σ h) μ`.
3. **General Fatou & Reverse-Fatou Inequalities (`integral_liminf_playAverage_le_liminf_integral`,
   `limsup_integral_le_integral_limsup_playAverage`)**:
   Proves both Fatou and reverse-Fatou on uniformly bounded Cesàro averages for every finite
   absorbing game `G : AbsGame A`, profile `σ`, and finite history `h`.
4. **Almost-Sure Convergence & Exact Pathwise Equality on Quitting Games**:
   Proves that under any subgame play-law `Law H.p (shiftPlan σ h) μ` of any finite quitting game
   `Q : QuittingGame I`, realized Cesàro averages converge `μ`-almost surely (`liminf = limsup`
   a.e.), so Fatou + reverse-Fatou collapse all four limits into exact equalities
   `∫ liminf avg = liminf ∫ avg = limsup ∫ avg = ∫ limsup avg`.
5. **Pathwise Subgame SPE Upgrade & `CardozoQuittingSPE2026` Instantiation**:
   - `pathwise_subgame_liminf_limsup_of_subgameDelivers`
   - `pathwise_subgame_liminf_limsup_of_isUndiscountedSPE`
   - `at_most_four_pathwise_subgame_liminf_limsup` (wiring `CardozoQuittingSPE2026.at_most_four`
     without weakening any Phase 9 theorem signature).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped Classical ENNReal
open Uniform.MathEconLib991
open Uniform.Cardozo
open Uniform.CardozoAbsorbing2026
open Uniform.CardozoQuittingSPE2026
open Uniform.Phase7
open Uniform.Phase9.PathwiseSPEHelpers

namespace Uniform.Phase10.PathwiseSubgameSPE

/-! ## Section 1: Shifted Subgame Plans, Play-Law Uniqueness, Boundedness & Integrability -/

section GeneralAbsorbing

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : I → Type} [∀ i, Fintype (A i)]

/-- Shift a chronological behavioral strategy `τ` to the subgame following finite history `h`. -/
def shiftBehavior {i : I} (τ : Behavior A i) (h : List (Action A)) : Behavior A i :=
  fun h' => τ (h ++ h')

/-- Shift a chronological public-history profile `σ : Plan A` to the subgame following `h`. -/
def shiftPlan (σ : Plan A) (h : List (Action A)) : Plan A :=
  fun i => shiftBehavior (σ i) h

/-- Shifting commutes with unilateral player strategy updates. -/
theorem shiftPlan_update (σ : Plan A) (i : I) (τ : Behavior A i) (h : List (Action A)) :
    shiftPlan (Function.update σ i τ) h =
      Function.update (shiftPlan σ h) i (shiftBehavior τ h) := by
  funext j h'
  by_cases hj : j = i
  · subst hj; simp [shiftPlan, shiftBehavior]
  · simp [shiftPlan, shiftBehavior, Function.update_of_ne hj]

/-- Anti-vacuity safeguard: for every finite absorbing game `G`, profile `σ`, and finite public
history `h`, there exists a unique subgame conditional play-law `Law G.p (shiftPlan σ h) μ`. -/
theorem unique_subgame_law [∀ i, Nonempty (A i)] (G : AbsGame A)
    (σ : Plan A) (h : List (Action A)) :
    ∃! μ : Measure (Play A), Law G.p (shiftPlan σ h) μ :=
  G.unique_law (shiftPlan σ h)

/-- Uniform pointwise bound on `playPayoff` along every play `x` and date `n`. -/
theorem abs_playPayoff_le_budget (G : AbsGame A) (i : I) (x : Play A) (n : ℕ) :
    |playPayoff G.g G.r i x n| ≤ G.budget := by
  induction n generalizing x with
  | zero =>
    rw [playPayoff]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (G.budget_bound (x 0).action i)
  | succ n ih =>
    rw [playPayoff]
    split_ifs
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (G.budget_bound (x 0).action i)
    · exact ih (tailPlay x)

/-- Uniform pointwise bound on `playAverage` along every play `x` and horizon `T`. -/
theorem abs_playAverage_le_budget (G : AbsGame A) (i : I) (x : Play A) (T : ℕ) :
    |playAverage G.g G.r i x T| ≤ G.budget := by
  by_cases hT : T = 0
  · subst hT
    simp [playAverage, G.budget_nonneg]
  · exact Cesaro.avg_bound (abs_playPayoff_le_budget G i x) (Nat.pos_of_ne_zero hT)

/-- Uniform pointwise bound on `liminf (playAverage ...)` along every play `x`. -/
theorem abs_liminf_playAverage_le_budget (G : AbsGame A) (i : I) (x : Play A) :
    |liminf (playAverage G.g G.r i x) atTop| ≤ G.budget :=
  Cesaro.lower_bound (abs_playPayoff_le_budget G i x)

/-- Uniform pointwise bound on `limsup (playAverage ...)` along every play `x`. -/
theorem abs_limsup_playAverage_le_budget (G : AbsGame A) (i : I) (x : Play A) :
    |limsup (playAverage G.g G.r i x) atTop| ≤ G.budget :=
  Cesaro.upper_bound (abs_playPayoff_le_budget G i x)

/-- Explicit measurability of `playAverage`, `liminf playAverage`, and `limsup playAverage`. -/
theorem playAverage_measurable_all (G : AbsGame A) (i : I) :
    (∀ T : ℕ, Measurable (fun x : Play A => playAverage G.g G.r i x T)) ∧
    Measurable (fun x : Play A => liminf (playAverage G.g G.r i x) atTop) ∧
    Measurable (fun x : Play A => limsup (playAverage G.g G.r i x) atTop) :=
  ⟨fun T => playAverage_measurable G.g G.r i T,
   Measurable.liminf (playAverage_measurable G.g G.r i),
   Measurable.limsup (playAverage_measurable G.g G.r i)⟩

/-- Explicit Bochner integrability of `playAverage`, `liminf playAverage`, and
`limsup playAverage` under any subgame play-law `Law G.p (shiftPlan σ h) μ`. -/
theorem playAverage_integrable_subgame [∀ i, Nonempty (A i)] (G : AbsGame A)
    (σ : Plan A) (h : List (Action A)) {μ : Measure (Play A)}
    (hμ : Law G.p (shiftPlan σ h) μ) (i : I) :
    (∀ T : ℕ, Integrable (fun x : Play A => playAverage G.g G.r i x T) μ) ∧
    Integrable (fun x : Play A => liminf (playAverage G.g G.r i x) atTop) μ ∧
    Integrable (fun x : Play A => limsup (playAverage G.g G.r i x) atTop) μ :=
  playAverage_integrable G.g G.p G.r G.prob hμ i

/-! ## Section 2: General Fatou & Reverse-Fatou on Uniformly Bounded Sequences -/

private lemma isBoundedUnder_of_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |f n| ≤ B) :
    IsBoundedUnder (· ≥ ·) atTop f ∧ IsBoundedUnder (· ≤ ·) atTop f :=
  ⟨⟨-B, eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hB n)).1)⟩,
   ⟨B, eventually_map.mpr (Eventually.of_forall fun n => (abs_le.mp (hB n)).2)⟩⟩

private lemma liminf_add_const_of_bdd {f : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |f n| ≤ B) (c : ℝ) :
    liminf (fun n => f n + c) atTop = liminf f atTop + c := by
  let e := OrderIso.addRight c
  have h1 := isBoundedUnder_of_abs_le hB
  have h2 := isBoundedUnder_of_abs_le (f := fun n => f n + c) (B := B + |c|) fun n =>
    (abs_add_le (f n) c).trans (add_le_add (hB n) le_rfl)
  exact (e.liminf_apply (u := f) h1.1 h1.2.isCoboundedUnder_ge
    h2.1 h2.2.isCoboundedUnder_ge).symm

private lemma liminf_neg_eq_neg_limsup {f : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |f n| ≤ B) :
    liminf (fun n => -f n) atTop = -limsup f atTop := by
  obtain ⟨lo, hi⟩ := isBoundedUnder_of_abs_le hB
  obtain ⟨ln, hn⟩ := isBoundedUnder_of_abs_le (f := fun n => -f n) (B := B)
    fun n => (abs_neg _).trans_le (hB n)
  apply le_antisymm
  · refine liminf_le_of_le ln fun b hb => ?_
    rw [le_neg]
    refine limsup_le_of_le lo.isCoboundedUnder_le ?_
    filter_upwards [hb] with n hnb
    exact le_neg.mp hnb
  · rw [neg_le]
    refine le_limsup_of_le hi fun b hb => ?_
    rw [neg_le]
    refine le_liminf_of_le hn.isCoboundedUnder_ge ?_
    filter_upwards [hb] with n hnb
    exact neg_le_neg hnb

private lemma ofReal_liminf_le {f : ℕ → ℝ} {B : ℝ}
    (hnn : ∀ n, 0 ≤ f n) (hB : ∀ n, f n ≤ B) :
    ENNReal.ofReal (liminf f atTop) ≤ liminf (fun n => ENNReal.ofReal (f n)) atTop := by
  have habs : ∀ n, |f n| ≤ B := fun n => by rw [abs_of_nonneg (hnn n)]; exact hB n
  obtain ⟨lo, hi⟩ := isBoundedUnder_of_abs_le habs
  have hlim_le : liminf f atTop ≤ B :=
    liminf_le_of_frequently_le (Eventually.of_forall hB).frequently lo
  have hlim_nn : 0 ≤ liminf f atTop :=
    le_liminf_of_le hi.isCoboundedUnder_ge (Eventually.of_forall hnn)
  have hrhs_le : liminf (fun n => ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le
      (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hB n)).frequently
  have hrhs_ne_top : liminf (fun n => ENNReal.ofReal (f n)) atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrhs_le
  rw [ENNReal.ofReal_le_iff_le_toReal hrhs_ne_top]
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hsub_lt : liminf f atTop - δ < liminf f atTop := by linarith
  have hev : ∀ᶠ n in atTop, liminf f atTop - δ < f n :=
    eventually_lt_of_lt_liminf hsub_lt lo
  have hof : ENNReal.ofReal (liminf f atTop - δ) ≤
      liminf (fun n => ENNReal.ofReal (f n)) atTop := by
    refine le_liminf_of_le ?_ ?_
    · exact isCoboundedUnder_ge_of_le atTop (fun n => ENNReal.ofReal_le_ofReal (hB n))
    · filter_upwards [hev] with n hn
      exact ENNReal.ofReal_le_ofReal hn.le
  have htr : liminf f atTop - δ ≤ (liminf (fun n => ENNReal.ofReal (f n)) atTop).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hrhs_ne_top).mp hof
  linarith

private lemma liminf_ofReal_le {f : ℕ → ℝ} {B : ℝ}
    (hnn : ∀ n, 0 ≤ f n) (hB : ∀ n, f n ≤ B) :
    liminf (fun n => ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal (liminf f atTop) := by
  have habs : ∀ n, |f n| ≤ B := fun n => by rw [abs_of_nonneg (hnn n)]; exact hB n
  obtain ⟨lo, hi⟩ := isBoundedUnder_of_abs_le habs
  have hlim_nn : 0 ≤ liminf f atTop :=
    le_liminf_of_le hi.isCoboundedUnder_ge (Eventually.of_forall hnn)
  have hrhs_le : liminf (fun n => ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal B :=
    liminf_le_of_frequently_le
      (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hB n)).frequently
  have hrhs_ne_top : liminf (fun n => ENNReal.ofReal (f n)) atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrhs_le
  rw [← ENNReal.ofReal_toReal hrhs_ne_top, ENNReal.ofReal_le_ofReal_iff hlim_nn]
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hlt : liminf f atTop < liminf f atTop + δ := by linarith
  have hfreq : ∃ᶠ n in atTop, f n < liminf f atTop + δ :=
    frequently_lt_of_liminf_lt hi.isCoboundedUnder_ge hlt
  have hle : liminf (fun n => ENNReal.ofReal (f n)) atTop ≤
      ENNReal.ofReal (liminf f atTop + δ) :=
    liminf_le_of_frequently_le (hfreq.mono fun n hn => ENNReal.ofReal_le_ofReal hn.le)
  have htr : (liminf (fun n => ENNReal.ofReal (f n)) atTop).toReal ≤ liminf f atTop + δ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  exact htr

/-- **Bochner Fatou's Lemma for Uniformly Bounded Measurable Sequences on a Probability Space.** -/
theorem integral_liminf_le_liminf_integral_of_bdd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f : ℕ → X → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hmeas : ∀ n, Measurable (f n))
    (hbdd : ∀ n x, |f n x| ≤ B) :
    (∫ x, liminf (fun n => f n x) atTop ∂μ) ≤
      liminf (fun n => ∫ x, f n x ∂μ) atTop := by
  let u : ℕ → X → ℝ := fun n x => f n x + B
  have hunn : ∀ n x, 0 ≤ u n x := fun n x => by
    dsimp only [u]; linarith [(abs_le.mp (hbdd n x)).1]
  have hubd : ∀ n x, u n x ≤ 2 * B := fun n x => by
    dsimp only [u]; linarith [(abs_le.mp (hbdd n x)).2]
  have humeas : ∀ n, Measurable (u n) := fun n => (hmeas n).add_const B
  have huint : ∀ n, Integrable (u n) μ := fun n =>
    Integrable.of_bound (humeas n).aestronglyMeasurable (2 * B)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hunn n x)]; exact hubd n x)
  have hlim_u_eq : ∀ x, liminf (fun n => u n x) atTop = liminf (fun n => f n x) atTop + B :=
    fun x => liminf_add_const_of_bdd (fun n => hbdd n x) B
  have hlim_u_nn : ∀ x, 0 ≤ liminf (fun n => u n x) atTop := fun x => by
    have habs : ∀ n, |u n x| ≤ 2 * B := fun n => by
      rw [abs_of_nonneg (hunn n x)]; exact hubd n x
    exact le_liminf_of_le (isBoundedUnder_of_abs_le habs).2.isCoboundedUnder_ge
      (Eventually.of_forall fun n => hunn n x)
  have hlim_u_le : ∀ x, liminf (fun n => u n x) atTop ≤ 2 * B := fun x => by
    have habs : ∀ n, |u n x| ≤ 2 * B := fun n => by
      rw [abs_of_nonneg (hunn n x)]; exact hubd n x
    exact liminf_le_of_frequently_le (Eventually.of_forall fun n => hubd n x).frequently
      (isBoundedUnder_of_abs_le habs).1
  have hlim_u_int : Integrable (fun x => liminf (fun n => u n x) atTop) μ :=
    Integrable.of_bound (Measurable.liminf humeas).aestronglyMeasurable (2 * B)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hlim_u_nn x)]; exact hlim_u_le x)
  have hfatou : ∫⁻ x, ENNReal.ofReal (liminf (fun n => u n x) atTop) ∂μ ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop := by
    calc ∫⁻ x, ENNReal.ofReal (liminf (fun n => u n x) atTop) ∂μ
        ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂μ :=
          lintegral_mono fun x => ofReal_liminf_le (fun n => hunn n x) (fun n => hubd n x)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop :=
          lintegral_liminf_le fun n => (humeas n).ennreal_ofReal
  have hlhs : ∫⁻ x, ENNReal.ofReal (liminf (fun n => u n x) atTop) ∂μ =
      ENNReal.ofReal (∫ x, liminf (fun n => u n x) atTop ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hlim_u_int (Eventually.of_forall hlim_u_nn)).symm
  have hrhs_fn : (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) =
      fun n => ENNReal.ofReal (∫ x, u n x ∂μ) := funext fun n =>
    (ofReal_integral_eq_lintegral_ofReal (huint n) (Eventually.of_forall (hunn n))).symm
  have hint_u_nn : ∀ n, 0 ≤ ∫ x, u n x ∂μ := fun n => integral_nonneg (hunn n)
  have hint_u_le : ∀ n, (∫ x, u n x ∂μ) ≤ 2 * B := fun n => by
    have := integral_mono (huint n) (integrable_const (2 * B)) (hubd n)
    simpa using this
  have hstep : ENNReal.ofReal (∫ x, liminf (fun n => u n x) atTop ∂μ) ≤
      ENNReal.ofReal (liminf (fun n => ∫ x, u n x ∂μ) atTop) := by
    rw [← hlhs]
    refine hfatou.trans ?_
    rw [hrhs_fn]
    exact liminf_ofReal_le hint_u_nn hint_u_le
  have hlim_int_nn : 0 ≤ liminf (fun n => ∫ x, u n x ∂μ) atTop := by
    have habs : ∀ n, |∫ x, u n x ∂μ| ≤ 2 * B := fun n => by
      rw [abs_of_nonneg (hint_u_nn n)]; exact hint_u_le n
    exact le_liminf_of_le (isBoundedUnder_of_abs_le habs).2.isCoboundedUnder_ge
      (Eventually.of_forall hint_u_nn)
  have hineq_u : (∫ x, liminf (fun n => u n x) atTop ∂μ) ≤
      liminf (fun n => ∫ x, u n x ∂μ) atTop :=
    (ENNReal.ofReal_le_ofReal_iff hlim_int_nn).mp hstep
  have hf_int : ∀ n, Integrable (f n) μ := fun n =>
    Integrable.of_bound (hmeas n).aestronglyMeasurable B
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbdd n x)
  have hlim_f_int : Integrable (fun x => liminf (fun n => f n x) atTop) μ :=
    Integrable.of_bound (Measurable.liminf hmeas).aestronglyMeasurable B
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        obtain ⟨lo, hi⟩ := isBoundedUnder_of_abs_le (fun n => hbdd n x)
        exact abs_le.mpr
          ⟨le_liminf_of_le hi.isCoboundedUnder_ge
              (Eventually.of_forall fun n => (abs_le.mp (hbdd n x)).1),
           liminf_le_of_frequently_le
              (Eventually.of_forall fun n => (abs_le.mp (hbdd n x)).2).frequently lo⟩)
  have hlhs_add : (∫ x, liminf (fun n => u n x) atTop ∂μ) =
      (∫ x, liminf (fun n => f n x) atTop ∂μ) + B := by
    simp_rw [hlim_u_eq]
    rw [integral_add hlim_f_int (integrable_const B)]
    simp
  have hrhs_add : liminf (fun n => ∫ x, u n x ∂μ) atTop =
      liminf (fun n => ∫ x, f n x ∂μ) atTop + B := by
    have hfn : (fun n => ∫ x, u n x ∂μ) = fun n => (∫ x, f n x ∂μ) + B := by
      funext n
      dsimp only [u]
      rw [integral_add (hf_int n) (integrable_const B)]
      simp
    rw [hfn]
    refine liminf_add_const_of_bdd (B := B) (fun n => ?_) B
    calc |∫ x, f n x ∂μ|
        ≤ ∫ x, |f n x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, B ∂μ := integral_mono (hf_int n).abs (integrable_const B) (hbdd n)
      _ = B := by simp
  rw [hlhs_add, hrhs_add] at hineq_u
  linarith

/-- **Bochner Reverse-Fatou Lemma for Uniformly Bounded Measurable Sequences.** -/
theorem limsup_integral_le_integral_limsup_of_bdd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f : ℕ → X → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ n, Measurable (f n))
    (hbdd : ∀ n x, |f n x| ≤ B) :
    limsup (fun n => ∫ x, f n x ∂μ) atTop ≤
      ∫ x, limsup (fun n => f n x) atTop ∂μ := by
  have hneg := integral_liminf_le_liminf_integral_of_bdd (μ := μ) (f := fun n x => -f n x) hB
    (fun n => (hmeas n).neg) (fun n x => (abs_neg _).trans_le (hbdd n x))
  have hlhs : (∫ x, liminf (fun n => -f n x) atTop ∂μ) =
      -(∫ x, limsup (fun n => f n x) atTop ∂μ) := by
    simp_rw [fun x => liminf_neg_eq_neg_limsup (fun n => hbdd n x)]
    exact integral_neg _
  have hint_bdd : ∀ n, |∫ x, f n x ∂μ| ≤ B := fun n => by
    have hf_int : Integrable (f n) μ :=
      Integrable.of_bound (hmeas n).aestronglyMeasurable B
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hbdd n x)
    calc |∫ x, f n x ∂μ|
        ≤ ∫ x, |f n x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, B ∂μ := integral_mono hf_int.abs (integrable_const B) (hbdd n)
      _ = B := by simp
  have hrhs : liminf (fun n => ∫ x, -f n x ∂μ) atTop =
      -limsup (fun n => ∫ x, f n x ∂μ) atTop := by
    simp_rw [integral_neg]
    exact liminf_neg_eq_neg_limsup hint_bdd
  rw [hlhs, hrhs] at hneg
  linarith

/-- **Subgame Fatou Inequality (`integral_liminf_playAverage_le_liminf_integral`):**
Under any subgame play-law `Law G.p (shiftPlan σ h) μ`, the pathwise expected `liminf` is bounded
above by the `liminf` of expected Cesàro averages. -/
theorem integral_liminf_playAverage_le_liminf_integral (G : AbsGame A)
    (σ : Plan A) (h : List (Action A)) {μ : Measure (Play A)}
    (hμ : Law G.p (shiftPlan σ h) μ) (i : I) :
    (∫ x, liminf (playAverage G.g G.r i x) atTop ∂μ) ≤
      liminf (fun T => ∫ x, playAverage G.g G.r i x T ∂μ) atTop := by
  have : IsProbabilityMeasure μ := hμ.1
  exact integral_liminf_le_liminf_integral_of_bdd G.budget_nonneg
    (playAverage_measurable G.g G.r i) (fun T x => abs_playAverage_le_budget G i x T)

/-- **Subgame Reverse-Fatou Inequality (`limsup_integral_le_integral_limsup_playAverage`):**
Under any subgame play-law `Law G.p (shiftPlan σ h) μ`, the `limsup` of expected Cesàro averages
is bounded above by the pathwise expected `limsup`. -/
theorem limsup_integral_le_integral_limsup_playAverage (G : AbsGame A)
    (σ : Plan A) (h : List (Action A)) {μ : Measure (Play A)}
    (hμ : Law G.p (shiftPlan σ h) μ) (i : I) :
    limsup (fun T => ∫ x, playAverage G.g G.r i x T ∂μ) atTop ≤
      ∫ x, limsup (playAverage G.g G.r i x) atTop ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  exact limsup_integral_le_integral_limsup_of_bdd G.budget_nonneg
    (playAverage_measurable G.g G.r i) (fun T x => abs_playAverage_le_budget G i x T)

/-- Whenever `playAverage` has `liminf = limsup` `μ`-a.e., Fatou and reverse-Fatou collapse all
four asymptotic expectations (`∫ liminf`, `liminf ∫`, `limsup ∫`, `∫ limsup`) into exact
equalities. -/
theorem pathwise_eq_expected_of_ae_liminf_eq_limsup (G : AbsGame A)
    (σ : Plan A) (h : List (Action A)) {μ : Measure (Play A)}
    (hμ : Law G.p (shiftPlan σ h) μ) (i : I)
    (hae : ∀ᵐ x ∂μ,
      liminf (playAverage G.g G.r i x) atTop = limsup (playAverage G.g G.r i x) atTop) :
    (∫ x, liminf (playAverage G.g G.r i x) atTop ∂μ) =
      liminf (fun T => ∫ x, playAverage G.g G.r i x T ∂μ) atTop ∧
    (∫ x, limsup (playAverage G.g G.r i x) atTop ∂μ) =
      limsup (fun T => ∫ x, playAverage G.g G.r i x T ∂μ) atTop ∧
    (∫ x, liminf (playAverage G.g G.r i x) atTop ∂μ) =
      ∫ x, limsup (playAverage G.g G.r i x) atTop ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hfat := integral_liminf_playAverage_le_liminf_integral G σ h hμ i
  have hrev := limsup_integral_le_integral_limsup_playAverage G σ h hμ i
  have heq : (∫ x, liminf (playAverage G.g G.r i x) atTop ∂μ) =
      ∫ x, limsup (playAverage G.g G.r i x) atTop ∂μ := integral_congr_ae hae
  have hbdd : ∀ T, |∫ x, playAverage G.g G.r i x T ∂μ| ≤ G.budget := fun T => by
    have hint : Integrable (fun x => playAverage G.g G.r i x T) μ :=
      Integrable.of_bound (playAverage_measurable G.g G.r i T).aestronglyMeasurable G.budget
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]; exact abs_playAverage_le_budget G i x T)
    calc |∫ x, playAverage G.g G.r i x T ∂μ|
        ≤ ∫ x, |playAverage G.g G.r i x T| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x, G.budget ∂μ :=
          integral_mono hint.abs (integrable_const G.budget)
            (fun x => abs_playAverage_le_budget G i x T)
      _ = G.budget := by simp
  obtain ⟨hlo, hhi⟩ := isBoundedUnder_of_abs_le hbdd
  have hle : liminf (fun T => ∫ x, playAverage G.g G.r i x T ∂μ) atTop ≤
      limsup (fun T => ∫ x, playAverage G.g G.r i x T ∂μ) atTop :=
    liminf_le_limsup hhi hlo
  exact ⟨by linarith, by linarith, heq⟩

end GeneralAbsorbing

/-! ## Section 3: Quitting-Game Almost-Sure Convergence & Subgame Play-Law Bridge -/

section QuittingPathwise

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Projected absorbing table `AbsGame (fun _ : I => Bool)` of a quitting game `Q`. -/
abbrev quittingAbs (Q : QuittingGame I) : AbsGame (fun _ : I => Bool) :=
  AbsGame.ofStochasticGame Q.toStochasticGame none

private lemma quittingAbs_p_of_quit (Q : QuittingGame I) (a : I → Bool)
    (hq : ∃ j : I, a j = true) : (quittingAbs Q).p a = 1 := by
  unfold quittingAbs AbsGame.ofStochasticGame exitProb stayProb
  unfold QuittingGame.toStochasticGame Game.ofRat quittingTransition
  simp only [FinDist.pure, sub_eq_self]
  split_ifs with h
  · simp
  · exact absurd hq h

private lemma quittingAbs_p_of_allFalse (Q : QuittingGame I) :
    (quittingAbs Q).p (fun _ => false) = 0 := by
  unfold quittingAbs AbsGame.ofStochasticGame exitProb stayProb
  unfold QuittingGame.toStochasticGame Game.ofRat quittingTransition
  simp [FinDist.pure]

private lemma weight_eq_zero_of_unstopped_quit (Q : QuittingGame I) :
    ∀ (k : ℕ) (ρ : Plan (fun _ : I => Bool)) (x : Play (fun _ : I => Bool)),
      (x k).stopped = false → (∃ j : I, (x k).action j = true) →
      weight (quittingAbs Q).p ρ x (k + 1) = 0
  | 0, ρ, x, hstop, hq => by
    rw [weight]
    simp only [hstop, Bool.false_eq_true, ↓reduceIte,
      quittingAbs_p_of_quit Q (x 0).action hq, sub_self, zero_mul, mul_zero]
  | k + 1, ρ, x, hstop, hq => by
    rw [weight]
    by_cases h0 : (x 0).stopped = true
    · simp only [h0, ↓reduceIte]
      have hne : ¬ (∀ m < k + 1, x (m + 1) = x 0) := by
        intro hall
        have heq := hall k (Nat.lt_succ_self k)
        have hs := congrArg Record.stopped heq
        rw [hstop, h0] at hs
        exact Bool.false_ne_true hs
      simp only [hne, ↓reduceIte, mul_zero]
    · have ih := weight_eq_zero_of_unstopped_quit Q k (after ρ (x 0).action) (tailPlay x) hstop hq
      simp [h0, ih]

private lemma weight_eq_zero_of_stopped_change (Q : QuittingGame I) :
    ∀ (k : ℕ) (ρ : Plan (fun _ : I => Bool)) (x : Play (fun _ : I => Bool)),
      (x k).stopped = true → x (k + 1) ≠ x k →
      weight (quittingAbs Q).p ρ x (k + 2) = 0
  | 0, ρ, x, hstop, hne => by
    rw [weight]
    simp only [hstop, ↓reduceIte]
    have hnot : ¬ (∀ m < 1, x (m + 1) = x 0) := fun hall => hne (hall 0 Nat.zero_lt_one)
    simp only [hnot, ↓reduceIte, mul_zero]
  | k + 1, ρ, x, hstop, hne => by
    rw [weight]
    by_cases h0 : (x 0).stopped = true
    · simp only [h0, ↓reduceIte]
      have hnot : ¬ (∀ m < k + 2, x (m + 1) = x 0) := by
        intro hall
        have h1 := hall k (by omega)
        have h2 := hall (k + 1) (by omega)
        exact hne (h2.trans h1.symm)
      simp only [hnot, ↓reduceIte, mul_zero]
    · have ih := weight_eq_zero_of_stopped_change Q k (after ρ (x 0).action) (tailPlay x) hstop hne
      simp [h0, ih]

private def recordEquiv (I : Type) :
    Record (fun _ : I => Bool) ≃ (I → Bool) × Bool where
  toFun r := (r.action, r.stopped)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private lemma measure_zero_of_prefix_weight_zero {p : (I → Bool) → ℝ}
    {ρ : Plan (fun _ : I => Bool)} {μ : Measure (Play (fun _ : I => Bool))}
    (hμ : Law p ρ μ) (n : ℕ) (P : Play (fun _ : I => Bool) → Prop)
    (hdep : ∀ x y, (∀ m < n, y m = x m) → (P y ↔ P x))
    (hzero : ∀ x, P x → weight p ρ x n = 0) :
    μ {x | P x} = 0 := by
  have : IsProbabilityMeasure μ := hμ.1
  let : Fintype (Record (fun _ : I => Bool)) :=
    Fintype.ofEquiv ((I → Bool) × Bool) (recordEquiv I).symm
  let d₀ : Record (fun _ : I => Bool) := ⟨fun _ => false, false⟩
  let ext (f : Fin n → Record (fun _ : I => Bool)) : Play (fun _ : I => Bool) :=
    fun m => if hm : m < n then f ⟨m, hm⟩ else d₀
  let S : Finset (Fin n → Record (fun _ : I => Bool)) :=
    Finset.univ.filter fun f => P (ext f)
  have hsub : {x | P x} ⊆ ⋃ f ∈ S, cylinder (ext f) n := by
    intro x hx
    let fx : Fin n → Record (fun _ : I => Bool) := fun m => x m.val
    have hag : ∀ m < n, x m = ext fx m := fun m hm => by simp [ext, fx, hm]
    have hPfx : P (ext fx) := (hdep (ext fx) x hag).mp hx
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ fx, hPfx⟩) hag
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff S.countable_toSet).mpr fun f hf => ?_
  have hPf : P (ext f) := (Finset.mem_filter.mp hf).2
  have hreal : μ.real (cylinder (ext f) n) = 0 := (hμ.2 (ext f) n).trans (hzero (ext f) hPf)
  unfold Measure.real at hreal
  exact (ENNReal.toReal_eq_zero_iff (μ (cylinder (ext f) n))).mp hreal |>.resolve_right
    (measure_ne_top μ _)

private lemma eventually_const_cesaro_tendsto {u : ℕ → ℝ} {N : ℕ} {L : ℝ}
    (hconst : ∀ n ≥ N, u n = L) :
    Tendsto (Cesaro.avg u) atTop (𝓝 L) := by
  let S₀ : ℝ := ∑ k ∈ Finset.range N, (u k - L)
  have hformula : ∀ n ≥ N, n > 0 → Cesaro.avg u n = L + S₀ / (n : ℝ) := by
    intro n hn hnpos
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hsplit : ∑ k ∈ Finset.range n, u k =
        (∑ k ∈ Finset.range N, u k) + ((n - N : ℕ) : ℝ) * L := by
      have hsub : Finset.range N ⊆ Finset.range n := Finset.range_mono hn
      rw [← Finset.sum_sdiff hsub, add_comm]
      congr 1
      have hcongr : ∑ k ∈ Finset.range n \ Finset.range N, u k =
          ∑ _k ∈ Finset.range n \ Finset.range N, L :=
        Finset.sum_congr rfl fun k hk => hconst k (by
          have := Finset.mem_sdiff.mp hk
          simp only [Finset.mem_range] at this
          omega)
      rw [hcongr, Finset.sum_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Finset.card_range, Finset.card_range, nsmul_eq_mul]
    have hsub_cast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hn
    have hS₀ : S₀ = (∑ k ∈ Finset.range N, u k) - (N : ℝ) * L := by
      simp [S₀, Finset.sum_sub_distrib]
    unfold Cesaro.avg
    rw [hsplit, hsub_cast]
    field_simp [hn_ne]
    linarith [hS₀]
  have hdiv : Tendsto (fun n : ℕ => S₀ / (n : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => S₀ * ((n : ℝ))⁻¹) atTop (𝓝 (S₀ * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h0
  have hlim : Tendsto (fun n : ℕ => L + S₀ / (n : ℝ)) atTop (𝓝 (L + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  exact (hformula n (le_trans (le_max_left _ _) hn) (lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) hn))).symm

private lemma playPayoff_after_stop {g r : (I → Bool) → I → ℝ} {i : I}
    {x : Play (fun _ : I => Bool)}
    (hpers : ∀ k, (x k).stopped = true → x (k + 1) = x k) :
    ∀ (k : ℕ), (x k).stopped = true → ∀ (n : ℕ), k < n →
      playPayoff g r i x n = r (x k).action i
  | 0, h0, n, hkn => by
    cases n with
    | zero => omega
    | succ m => simp [playPayoff, h0]
  | k + 1, hk, n, hkn => by
    cases n with
    | zero => omega
    | succ m =>
      by_cases h0 : (x 0).stopped = true
      · have hsame : ∀ t : ℕ, x t = x 0 := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            have ht : (x t).stopped = true := by rw [ih]; exact h0
            rw [hpers t ht, ih]
        simp only [playPayoff, h0, ↓reduceIte]
        rw [hsame (k + 1)]
      · simp only [playPayoff, h0]
        exact playPayoff_after_stop (x := tailPlay x)
          (fun j hj => hpers (j + 1) hj) k hk m (by omega)

private lemma playPayoff_of_never_stopped {g r : (I → Bool) → I → ℝ} {i : I}
    {x : Play (fun _ : I => Bool)}
    (hnever : ∀ k, (x k).stopped = false)
    (hall : ∀ k, (x k).action = fun _ => false) :
    ∀ n : ℕ, playPayoff g r i x n = g (fun _ => false) i
  | 0 => by simp [playPayoff, hall 0]
  | n + 1 => by
    simp only [playPayoff, hnever 0, Bool.false_eq_true, ↓reduceIte]
    exact playPayoff_of_never_stopped (x := tailPlay x)
      (fun k => hnever (k + 1)) (fun k => hall (k + 1)) n

/-- **Almost-Sure Convergence of Realized Cesàro Averages on Any Finite Quitting Game:**
Under ANY behavioral profile `σ`, ANY finite history `h`, and ANY consistent subgame play-law
`Law (quittingAbs Q).p (shiftPlan σ h) μ`, realized Cesàro averages converge `μ`-almost surely,
so `liminf = limsup` `μ`-a.e. -/
theorem quitting_ae_liminf_eq_limsup (Q : QuittingGame I)
    (σ : Plan (fun _ : I => Bool)) (h : List (I → Bool))
    {μ : Measure (Play (fun _ : I => Bool))}
    (hμ : Law (quittingAbs Q).p (shiftPlan σ h) μ) (i : I) :
    ∀ᵐ x ∂μ,
      liminf (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop =
      limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop := by
  let H := quittingAbs Q
  have hbad1 : ∀ k : ℕ, μ {x : Play (fun _ : I => Bool) |
      (x k).stopped = false ∧ ∃ j : I, (x k).action j = true} = 0 := fun k =>
    measure_zero_of_prefix_weight_zero hμ (k + 1) _
      (fun x y hag => by rw [hag k (Nat.lt_succ_self k)])
      (fun x hx => weight_eq_zero_of_unstopped_quit Q k (shiftPlan σ h) x hx.1 hx.2)
  have hbad2 : ∀ k : ℕ, μ {x : Play (fun _ : I => Bool) |
      (x k).stopped = true ∧ x (k + 1) ≠ x k} = 0 := fun k =>
    measure_zero_of_prefix_weight_zero hμ (k + 2) _
      (fun x y hag => by rw [hag k (by omega), hag (k + 1) (by omega)])
      (fun x hx => weight_eq_zero_of_stopped_change Q k (shiftPlan σ h) x hx.1 hx.2)
  have hgood1 : ∀ᵐ x ∂μ, ∀ k : ℕ, (x k).stopped = false → ∀ j : I, (x k).action j = false := by
    rw [ae_all_iff]
    intro k
    have h0 : μ {x | ¬ ((x k).stopped = false → ∀ j : I, (x k).action j = false)} = 0 := by
      have heq : {x : Play (fun _ : I => Bool) |
          ¬ ((x k).stopped = false → ∀ j : I, (x k).action j = false)} =
          {x | (x k).stopped = false ∧ ∃ j : I, (x k).action j = true} := by
        ext x
        simp only [Set.mem_ofPred_eq, not_imp, not_forall, Bool.eq_false_iff, not_not]
      rw [heq]
      exact hbad1 k
    exact ae_iff.mpr h0
  have hgood2 : ∀ᵐ x ∂μ, ∀ k : ℕ, (x k).stopped = true → x (k + 1) = x k := by
    rw [ae_all_iff]
    intro k
    have h0 : μ {x | ¬ ((x k).stopped = true → x (k + 1) = x k)} = 0 := by
      have heq : {x : Play (fun _ : I => Bool) | ¬ ((x k).stopped = true → x (k + 1) = x k)} =
          {x | (x k).stopped = true ∧ x (k + 1) ≠ x k} := by
        ext x
        simp only [Set.mem_ofPred_eq, not_imp]
      rw [heq]
      exact hbad2 k
    exact ae_iff.mpr h0
  filter_upwards [hgood1, hgood2] with x hg1 hg2
  have hconv : ∃ L : ℝ, Tendsto (playAverage H.g H.r i x) atTop (𝓝 L) := by
    by_cases hstop : ∃ k : ℕ, (x k).stopped = true
    · obtain ⟨k, hk⟩ := hstop
      refine ⟨H.r (x k).action i, ?_⟩
      exact eventually_const_cesaro_tendsto (N := k + 1) fun n hn =>
        playPayoff_after_stop hg2 k hk n (by omega)
    · have hnever : ∀ k : ℕ, (x k).stopped = false := fun k =>
        Bool.eq_false_iff.mpr fun ht => hstop ⟨k, ht⟩
      have hall : ∀ k : ℕ, (x k).action = fun _ => false := fun k =>
        funext fun j => hg1 k (hnever k) j
      refine ⟨H.g (fun _ => false) i, ?_⟩
      exact eventually_const_cesaro_tendsto (N := 0) fun n _ =>
        playPayoff_of_never_stopped hnever hall n
  obtain ⟨L, hL⟩ := hconv
  rw [hL.liminf_eq, hL.limsup_eq]

/-- **Exact Pathwise-to-Expected Identity for Quitting-Game Subgames:**
Combining Fatou, reverse-Fatou, and `quitting_ae_liminf_eq_limsup`, pathwise `E[liminf avg_n]`
and `E[limsup avg_n]` coincide identically with `liminf E[avg_n]` and `limsup E[avg_n]` under
every subgame conditional play-law `Law (quittingAbs Q).p (shiftPlan σ h) μ`. -/
theorem quitting_pathwise_eq_expected (Q : QuittingGame I)
    (σ : Plan (fun _ : I => Bool)) (h : List (I → Bool))
    {μ : Measure (Play (fun _ : I => Bool))}
    (hμ : Law (quittingAbs Q).p (shiftPlan σ h) μ) (i : I) :
    (∫ x, liminf (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) =
      liminf (fun T => ∫ x, playAverage (quittingAbs Q).g (quittingAbs Q).r i x T ∂μ) atTop ∧
    (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) =
      limsup (fun T => ∫ x, playAverage (quittingAbs Q).g (quittingAbs Q).r i x T ∂μ) atTop ∧
    (∫ x, liminf (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) =
      ∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ :=
  pathwise_eq_expected_of_ae_liminf_eq_limsup (quittingAbs Q) σ h hμ i
    (quitting_ae_liminf_eq_limsup Q σ h hμ i)

/-! ## Section 4: Subgame History Bridge & `CardozoQuittingSPE2026` Pathwise Upgrade -/

/-- Extract the chronological public-history `Plan (fun _ : I => Bool)` at the live state `none`
from any behavioral profile `σ : Profile (@quittingAction I)` on `Q.toStochasticGame`. -/
def planOfQuittingProfile (σ : Profile (@quittingAction I)) : Plan (fun _ : I => Bool) :=
  fun i h => σ i (liftLiveHist none h.reverse) none

lemma planOfQuittingProfile_update (σ : Profile (@quittingAction I)) (i : I)
    (τ : Strategy (@quittingAction I) i) :
    planOfQuittingProfile (Function.update σ i τ) =
      Function.update (planOfQuittingProfile σ) i
        (fun h => τ (liftLiveHist none h.reverse) none) := by
  funext j h
  by_cases hj : j = i
  · subst hj; simp [planOfQuittingProfile, Function.update]; rfl
  · simp [planOfQuittingProfile, Function.update, hj]; rfl

private lemma subgame_stage_eq_quittingAbs_stage (Q : QuittingGame I) (i : I) :
    ∀ (t : ℕ) (σ : Profile (@quittingAction I)) (l : List (I → Bool))
      (ρ : AbsProfile (fun _ : I => Bool)),
      (∀ (j : I) (m : List (I → Bool)),
        σ j (liftLiveHist none (m ++ l)) none = ρ j m) →
      Q.toStochasticGame.stage σ i t (liftLiveHist none l) none =
        (quittingAbs Q).stage i ρ t
  | 0, σ, l, ρ, hinv => by
    have hlaw : jointLaw σ (liftLiveHist none l) none = FinDist.productD (absRow ρ) := by
      unfold jointLaw absRow
      congr 1
      funext j
      simpa using hinv j []
    unfold Game.stage AbsGame.stage
    rw [hlaw]
    unfold FinDist.expect FinDist.productD absRow quittingAbs AbsGame.ofStochasticGame
    exact Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ => rfl
  | n + 1, σ, l, ρ, hinv => by
    have hlaw : jointLaw σ (liftLiveHist none l) none = FinDist.productD (absRow ρ) := by
      unfold jointLaw absRow
      congr 1
      funext j
      simpa using hinv j []
    rw [Game.stage_succ, hlaw, AbsGame.stage]
    unfold FinDist.expect FinDist.productD absRow
    refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun a _ => ?_
    congr 1
    dsimp only
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (none : QuittingState I))]
    have hcons : (⟨none, a⟩ :: liftLiveHist none l) = liftLiveHist none (a :: l) := rfl
    have hlive : (Q.toStochasticGame.transition none a).pmf none *
        Q.toStochasticGame.stage σ i n (⟨none, a⟩ :: liftLiveHist none l) none =
        (1 - (quittingAbs Q).p a) * (quittingAbs Q).stage i (absAfter ρ a) n := by
      have hp : (Q.toStochasticGame.transition none a).pmf none = 1 - (quittingAbs Q).p a := by
        dsimp only [quittingAbs, AbsGame.ofStochasticGame, exitProb, stayProb]
        ring
      let aB : I → Bool := a
      rw [hp, hcons]
      congr 1
      refine subgame_stage_eq_quittingAbs_stage Q i n σ (aB :: l) (absAfter ρ aB) fun j m => ?_
      have happ : m ++ (aB :: l) = (m ++ [aB]) ++ l := by simp
      rw [happ]
      exact hinv j (m ++ [aB])
    have habs_sum : (∑ s' ∈ Finset.univ.erase (none : QuittingState I),
        (Q.toStochasticGame.transition none a).pmf s' *
          Q.toStochasticGame.stage σ i n (⟨none, a⟩ :: liftLiveHist none l) s') =
        (quittingAbs Q).p a * (quittingAbs Q).r a i := by
      rw [AbsGame.ofStochasticGame_mul_r]
      unfold exitReward
      refine Finset.sum_congr rfl fun s' hs' => ?_
      rw [stage_eq_absorbingPayoff_of_ne (quittingGame_isAbsorbingGame Q) σ i n _
        (Finset.ne_of_mem_erase hs')]
    rw [hlive, habs_sum]

/-- Exact alignment between subgame play-law expected Cesàro average under
`Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ` and UNIFORM's
`average (subgameStream Q.toStochasticGame (liftLiveHist none h.reverse) none σ i) T`. -/
theorem integral_playAverage_subgame_eq (Q : QuittingGame I)
    (σ : Profile (@quittingAction I)) (h : List (I → Bool))
    {μ : Measure (Play (fun _ : I => Bool))}
    (hμ : Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ)
    (i : I) (T : ℕ) :
    (∫ x, playAverage (quittingAbs Q).g (quittingAbs Q).r i x T ∂μ) =
      average (subgameStream Q.toStochasticGame (liftLiveHist none h.reverse) none σ i) T := by
  have h1 := ((quittingAbs Q).law_integrals hμ i T).1
  rw [h1, (quittingAbs Q).finite_formula]
  unfold average subgameStream
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  refine subgame_stage_eq_quittingAbs_stage Q i t σ h.reverse
    (internal (shiftPlan (planOfQuittingProfile σ) h)) fun j m => ?_
  simp only [internal, encode, shiftPlan, shiftBehavior, planOfQuittingProfile,
    List.reverse_append, List.reverse_reverse]

/-- **P2 Pathwise Subgame `liminf`/`limsup` Upgrade from `SubgameDelivers`:**
For every finite quitting game `Q`, eventual `SubgameDelivers` at tolerance `ε` implies full
pathwise expectation bounds `E[liminf avg_n]` and `E[limsup avg_n]` under every subgame
conditional play-law `Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ` and
every unilateral deviation `τ` across all finite public histories `h : List (I → Bool)`. -/
theorem pathwise_subgame_liminf_limsup_of_subgameDelivers (Q : QuittingGame I)
    (v : History (@quittingAction I) → QuittingState I → I → ℝ) (ε : ℝ)
    (σ : Profile (@quittingAction I)) (N : ℕ)
    (hAvg : ∀ n ≥ N, SubgameDelivers Q.toStochasticGame (fun x => average x n) v ε σ)
    (h : List (I → Bool)) (i : I)
    {μ : Measure (Play (fun _ : I => Bool))}
    (hμ : Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ) :
    v (liftLiveHist none h.reverse) none i - ε ≤
      (∫ x, liminf (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) ∧
    (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) ≤
      v (liftLiveHist none h.reverse) none i + ε ∧
    ∀ (τ : Strategy (@quittingAction I) i) (ν : Measure (Play (fun _ : I => Bool))),
      Law (quittingAbs Q).p
        (shiftPlan (planOfQuittingProfile (Function.update σ i τ)) h) ν →
      (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂ν) ≤
        v (liftLiveHist none h.reverse) none i + 2 * ε ∧
      (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂ν) ≤
        (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) + ε := by
  obtain ⟨heq_lo, heq_hi, _⟩ := quitting_pathwise_eq_expected Q (planOfQuittingProfile σ) h hμ i
  have hfn_base :
      (fun T => ∫ x, playAverage (quittingAbs Q).g (quittingAbs Q).r i x T ∂μ) =
      fun T => average
        (subgameStream Q.toStochasticGame (liftLiveHist none h.reverse) none σ i) T :=
    funext fun T => integral_playAverage_subgame_eq Q σ h hμ i T
  rw [heq_lo, heq_hi, hfn_base]
  refine ⟨subgame_liminf_ge_of_subgameDelivers Q.toStochasticGame v ε σ N hAvg
      (liftLiveHist none h.reverse) none i,
    subgame_limsup_le_of_subgameDelivers Q.toStochasticGame v ε σ N hAvg
      (liftLiveHist none h.reverse) none i,
    fun τ ν hν => ?_⟩
  obtain ⟨_, heq_dev, _⟩ :=
    quitting_pathwise_eq_expected Q (planOfQuittingProfile (Function.update σ i τ)) h hν i
  have hfn_dev :
      (fun T => ∫ x, playAverage (quittingAbs Q).g (quittingAbs Q).r i x T ∂ν) =
      fun T => average (subgameStream Q.toStochasticGame (liftLiveHist none h.reverse) none
        (Function.update σ i τ) i) T :=
    funext fun T => integral_playAverage_subgame_eq Q (Function.update σ i τ) h hν i T
  rw [heq_dev, hfn_dev]
  exact subgame_deviation_limsup_le_of_subgameDelivers Q.toStochasticGame v ε σ N hAvg
    (liftLiveHist none h.reverse) none i (Function.update σ i τ)
    (fun j hj => Function.update_of_ne hj _ _)

/-- **P2 Pathwise Subgame `liminf`/`limsup` Upgrade for Any Undiscounted SPE:**
Upgrades any `IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ` directly to pathwise
  `E[liminf avg_n]` and `E[limsup avg_n]` bounds under every subgame play-law
  `Law p (shiftPlan σ h) μ`, together with the anti-vacuity law existence/uniqueness witness. -/
theorem pathwise_subgame_liminf_limsup_of_isUndiscountedSPE (Q : QuittingGame I)
    (ε : ℝ) (σ : Profile (@quittingAction I))
    (hSPE : IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ) :
    (∀ (ρ : Plan (fun _ : I => Bool)) (h : List (I → Bool)),
      ∃! μ : Measure (Play (fun _ : I => Bool)), Law (quittingAbs Q).p (shiftPlan ρ h) μ) ∧
    ∃ v : History (@quittingAction I) → QuittingState I → I → ℝ,
      ∀ (h : List (I → Bool)) (i : I) (μ : Measure (Play (fun _ : I => Bool))),
        Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ →
        v (liftLiveHist none h.reverse) none i - ε ≤
          (∫ x, liminf (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) ∧
        (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) ≤
          v (liftLiveHist none h.reverse) none i + ε ∧
        ∀ (τ : Strategy (@quittingAction I) i) (ν : Measure (Play (fun _ : I => Bool))),
          Law (quittingAbs Q).p
            (shiftPlan (planOfQuittingProfile (Function.update σ i τ)) h) ν →
          (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂ν) ≤
            v (liftLiveHist none h.reverse) none i + 2 * ε ∧
          (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂ν) ≤
            (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) + ε := by
  obtain ⟨v, N, _, _, _, _, hAvg, _⟩ := hSPE
  exact ⟨fun ρ h => unique_subgame_law (quittingAbs Q) ρ h,
    v, fun h i _ hμ => pathwise_subgame_liminf_limsup_of_subgameDelivers Q v ε σ N hAvg h i hμ⟩

/-- **Downstream `CardozoQuittingSPE2026.at_most_four` Pathwise Subgame SPE Theorem:**
Every finite quitting game with `|I| ≤ 4` admits a periodic profile `σ` satisfying full pathwise
`E[liminf avg_n]` and `E[limsup avg_n]` subgame-perfect `ε`-equilibrium under every subgame
conditional play-law `Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ` for all
finite public histories `h` and all unilateral behavioral deviations `τ`, together with the
anti-vacuity uniqueness witness `∀ ρ h, ∃! μ, Law p (shiftPlan ρ h) μ`. -/
theorem at_most_four_pathwise_subgame_liminf_limsup
    (hCard : Fintype.card I ≤ 4) (Q : QuittingGame I) {ε : ℝ} (hε : 0 < ε) :
    (∀ (ρ : Plan (fun _ : I => Bool)) (h : List (I → Bool)),
      ∃! μ : Measure (Play (fun _ : I => Bool)), Law (quittingAbs Q).p (shiftPlan ρ h) μ) ∧
    ∃ (p : ℕ) (σ : Profile (@quittingAction I))
      (v : History (@quittingAction I) → QuittingState I → I → ℝ),
      IsPeriodicProfile p σ ∧
      ∀ (h : List (I → Bool)) (i : I) (μ : Measure (Play (fun _ : I => Bool))),
        Law (quittingAbs Q).p (shiftPlan (planOfQuittingProfile σ) h) μ →
        v (liftLiveHist none h.reverse) none i - ε ≤
          (∫ x, liminf (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) ∧
        (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) ≤
          v (liftLiveHist none h.reverse) none i + ε ∧
        ∀ (τ : Strategy (@quittingAction I) i) (ν : Measure (Play (fun _ : I => Bool))),
          Law (quittingAbs Q).p
            (shiftPlan (planOfQuittingProfile (Function.update σ i τ)) h) ν →
          (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂ν) ≤
            v (liftLiveHist none h.reverse) none i + 2 * ε ∧
          (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂ν) ≤
            (∫ x, limsup (playAverage (quittingAbs Q).g (quittingAbs Q).r i x) atTop ∂μ) + ε := by
  obtain ⟨p, σ, hPer, hSPE⟩ := Uniform.CardozoQuittingSPE2026.at_most_four hCard Q ε hε
  obtain ⟨huniq, v, hv⟩ := pathwise_subgame_liminf_limsup_of_isUndiscountedSPE Q ε σ hSPE
  exact ⟨huniq, p, σ, v, hPer, hv⟩

end QuittingPathwise

end Uniform.Phase10.PathwiseSubgameSPE
