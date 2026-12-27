/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Descent

/-! # Continuous descent price from bounded finite lists -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Set

def box (Q : QuittingGame I) : Set (Space I) :=
  Icc (fun _ => -Q.toStochasticGame.payoffBound) (fun _ => Q.toStochasticGame.payoffBound)

lemma box_iff {x : Space I} :
    x ∈ box Q ↔ ∀ i, |x i| ≤ Q.toStochasticGame.payoffBound :=
  ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩, fun h =>
    ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

def output (Q : QuittingGame I) (p : QuitRow I) (x : Space I) (i : I) :=
  advance Q p i (x i)

lemma output_mem (p : QuitRow I) {x : Space I} (h : x ∈ box Q) : output Q p x ∈ box Q :=
  box_iff.mpr fun i => advance_bound Q p i (box_iff.mp h i)

lemma advance_lip (Q : QuittingGame I) (p : QuitRow I) (x y : Space I) (i : I) :
    |advance Q p i (x i) - advance Q p i (y i)| ≤ dist x y := by
  rw [advance_difference]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hazard_nonneg ..))).trans
    (by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i)

lemma output_lip (Q : QuittingGame I) (p : QuitRow I) (x y : Space I) :
    dist (output Q p x) (output Q p y) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).mpr fun i => by rw [Real.dist_eq]; exact advance_lip Q p x y i

def score (Q : QuittingGame I) (θ : ℝ) (x : Space I) (p : QuitRow I) (i : I) :=
  advance Q (soloRow p i true) i (x i) - θ * quitRate p i -
    advance Q (soloRow p i false) i (x i)

def Passes (Q : QuittingGame I) (θ η : ℝ) (x : Space I) (p : QuitRow I) : Prop :=
  ∀ i, (0 < quitRate p i → -η ≤ score Q θ x p i) ∧
       (quitRate p i < 1 → score Q θ x p i ≤ η)

variable {θ η M : ℝ} {x : Space I} {p : QuitRow I}

lemma Passes.nearby (h : Passes Q θ (η / 2) x p) {y : Space I} (hd : dist x y ≤ η / 2) :
    Passes Q θ η y p := by
  intro i
  have he : advance Q (soloRow p i true) i (y i) = advance Q (soloRow p i true) i (x i) := by
    rw [advance, advance, hazard_forced, sub_self, zero_mul, zero_mul]
  have hw := abs_le.mp ((advance_lip Q (soloRow p i false) x y i).trans hd)
  obtain ⟨hl, hu⟩ := h i
  unfold score at *
  rw [he]
  constructor
  · intro hi; linarith [hl hi]
  · intro hi; linarith [hu hi]

/-- All attainable total hazards with the specified terminal vector. -/
def totals (Q : QuittingGame I) (θ η : ℝ) (x : Space I) : Set ℝ :=
  {m | ∃ (n : ℕ) (p : ℕ → QuitRow I) (v : ℕ → Space I),
    m = ∑ t ∈ Finset.range n, hazard Q.toStochasticGame none (p t) ∧ v n = x ∧
    (∀ t ≤ n, v t ∈ box Q) ∧
    ∀ t < n, v t = output Q (p t) (v (t + 1)) ∧ Passes Q θ η (v (t + 1)) (p t)}

lemma totals_zero (h : x ∈ box Q) : 0 ∈ totals Q θ η x :=
  ⟨0, fun _ => pureQuittingRow (fun _ => false), fun _ => x, by simp, rfl,
    fun _ _ => h, fun _ ht => by omega⟩

lemma totals_extend (hx : x ∈ box Q) (hp : Passes Q θ η x p) {m : ℝ}
    (h : m ∈ totals Q θ η (output Q p x)) :
    m + hazard Q.toStochasticGame none p ∈ totals Q θ η x := by
  obtain ⟨n, r, v, rfl, hv, hb, hs⟩ := h
  let y := Function.update r n p
  let w := Function.update v (n + 1) x
  refine ⟨n + 1, y, w, ?_, Function.update_self .., ?_, ?_⟩
  · rw [Finset.sum_range_succ, show y n = p from Function.update_self ..]
    exact congrArg (· + hazard Q.toStochasticGame none p) (Finset.sum_congr rfl fun k hk =>
      by rw [show y k = r k from Function.update_of_ne (Finset.mem_range.mp hk).ne _ _])
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rwa [show w _ = x from Function.update_self ..]
    · rw [show w t = v t from Function.update_of_ne ht.ne _ _]
      exact hb _ (by omega)
  · intro t ht
    rw [show w t = v t from Function.update_of_ne ht.ne _ _]
    by_cases he : t = n
    · subst t
      rw [show y n = p from Function.update_self ..,
        show w (n + 1) = x from Function.update_self ..]
      exact ⟨hv, hp⟩
    · rw [show y t = r t from Function.update_of_ne he _ _,
        show w (t + 1) = v (t + 1) from Function.update_of_ne (by omega) _ _]
      exact hs _ (by omega)

/-- Infimal convolution with a multiple of the sup distance. The far terms
are expensive even after allowing one full unit of new hazard. -/
theorem price_of_bound (he : 0 < η) (hm : 0 < M)
    (h : ∀ x ∈ box Q, ∀ m ∈ totals Q θ η x, m ≤ M) :
    ∃ L : Space I → ℝ, Continuous L ∧ (∀ x ∈ box Q, 0 ≤ L x) ∧
      ∀ x ∈ box Q, ∀ p, Passes Q θ (η / 2) x p →
        L (output Q p x) + hazard Q.toStochasticGame none p ≤ L x := by
  let V (x) := sSup (totals Q θ η x)
  have bd (x) (hx : x ∈ box Q) : BddAbove (totals Q θ η x) := ⟨M, h x hx⟩
  have nn (x) (hx : x ∈ box Q) : 0 ≤ V x := le_csSup (bd x hx) (totals_zero hx)
  have upper (x) (hx : x ∈ box Q) : V x ≤ M := csSup_le ⟨0, totals_zero hx⟩ (h x hx)
  let T := (M + 1) / (η / 2)
  have ht : 0 < T := by unfold T; positivity
  let A (x) := (fun y => V y + T * dist x y) '' box Q
  let L (x) := sInf (A x)
  have hz : (0 : Space I) ∈ box Q :=
    box_iff.mpr fun _ => by simpa using Q.toStochasticGame.payoffBound_nonneg
  have ne (x) : (A x).Nonempty := ⟨_, 0, hz, rfl⟩
  have low (x) : ∀ z ∈ A x, 0 ≤ z := by
    rintro _ ⟨y, hy, rfl⟩
    exact add_nonneg (nn y hy) (mul_nonneg ht.le dist_nonneg)
  have le (x y) (hy : y ∈ box Q) : L x ≤ V y + T * dist x y :=
    csInf_le (show BddBelow (A x) from ⟨0, low x⟩) ⟨y, hy, rfl⟩
  have lip (x y) : L x - L y ≤ T * dist x y := by
    rw [sub_le_comm]
    refine le_csInf (ne y) ?_
    rintro _ ⟨z, hz', rfl⟩
    linarith [le x z hz', mul_le_mul_of_nonneg_left (dist_triangle x y z) ht.le]
  refine ⟨L, ?_, fun x _ => le_csInf (ne x) (low x), ?_⟩
  · apply (show LipschitzWith ⟨T, ht.le⟩ L from ?_).continuous
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨lip x y, by rw [dist_comm]; exact lip y x⟩
  intro x hx p hp
  refine le_csInf (ne x) ?_
  rintro _ ⟨y, hy, rfl⟩
  by_cases hd : dist x y ≤ η / 2
  · have hv : V (output Q p y) ≤ V y - hazard Q.toStochasticGame none p := by
      refine csSup_le ⟨0, totals_zero (output_mem p hy)⟩ fun m hm' => ?_
      exact le_sub_iff_add_le.mpr (le_csSup (bd y hy) (totals_extend hy (hp.nearby hd) hm'))
    linarith only [hv, le (output Q p x) _ (output_mem p hy),
      mul_le_mul_of_nonneg_left (output_lip Q p x y) ht.le]
  · have hfar : M + 1 ≤ T * dist x y :=
      (div_mul_cancel₀ _ (half_pos he).ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hd) ht.le)
    have hl := le (output Q p x) _ (output_mem p hx)
    rw [dist_self, mul_zero, add_zero] at hl
    linarith [upper _ (output_mem p hx), hazard_le_one Q.toStochasticGame none p, nn y hy]

end Uniform.Frontier.CardozoQuittingSPE2026
