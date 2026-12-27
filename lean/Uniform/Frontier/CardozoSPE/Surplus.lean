/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Obstruction

/-! # Local incentives in the positive-payoff region -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def Good (t : ℕ) : Prop := ∀ i, i ≠ 0 → 1 / 100000 ≤ D.u t i

def Small (t : ℕ) (i : Player) : Prop :=
  D.p t i + (1 - D.q t) * (100000000 * D.d (t + 1) i) ≤ 100000000 * D.d t i

lemma small_of_gap (ht : t < D.n) (i : Player)
    (hi : 1 / 100000000 ≤ D.u t i - quitPay (D.p t) i) : D.Small t i := by
  unfold Small
  linarith only [D.budget ht i, mul_le_mul_of_nonneg_left hi (D.unit t i).1]

lemma small_rate (ht : t < D.n) {i} (hi : D.Small t i) :
    D.p t i ≤ 100000000 * δ := by
  unfold Small at hi
  linarith only [hi, mul_nonneg (D.survive t) (D.atCut ht i).1, (D.atCut ht.le i).2]

lemma wait_actual (ht : t < D.n) (i : Player) :
    waitPay (D.p t) i (D.u (t + 1) i) ≤ D.u t i := by
  rw [p, ← evaluate_wait]; exact D.cap t ht i false

lemma small_two (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Good (t + 1)) : D.Small t 2 := by
  have hb : 1 / 100000 ≤ (1 - D.p t 0) * D.u (t + 1) 2 + D.p t 0 / 200 := by
    linarith only [mul_le_mul_of_nonneg_left (h 2 (by decide))
      (sub_nonneg.mpr (D.unit t 0).2), (D.unit t 0).1]
  have ha := D.opponents_wait ht (by linarith only [he] : δ ≤ 1 / 10 ^ 15)
  apply D.small_of_gap ht
  have hw := D.wait_actual ht 2
  simp only [waitPay, quitPay] at hw ⊢
  have hn := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 300) ha
  linarith only [hw, mul_le_mul ha hb (by norm_num) hn]

lemma common_wait (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Good (t + 1)) :
    1 / 400 ≤ waitAll (D.p t) := by
  have ha := D.opponents_wait ht (by linarith only [he] : δ ≤ 1 / 10 ^ 15)
  have hb : 9 / 10 ≤ 1 - D.p t 2 := by linarith only [he, D.small_rate ht (D.small_two he ht h)]
  have hn := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 300) ha
  unfold waitAll
  linarith only [mul_le_mul ha hb (by norm_num) hn]

lemma good_wait (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Good (t + 1))
    (i : Player) (hi : i ≠ 0) :
    (1 - D.p t 0) * (1 / 40000000) + waitPay (D.p t) i 0 ≤ D.u t i := by
  have ha := D.common_wait he ht h
  have hb := h i hi
  have hn := mul_le_mul ha hb (by norm_num) (le_trans (by norm_num) ha)
  have hl := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr (D.unit t 0).2)
  have hw := D.wait_actual ht i
  rw [p, ← evaluate_wait, advance] at hw
  rw [p, ← evaluate_wait, advance, mul_zero, add_zero]
  refine le_trans (add_comm ..).le ?_
  apply le_trans _ hw
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (rival_le_hazard fiveGame (D.row t) i) 1)
      (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 100000) hb))
  rw [survival]
  unfold p at hl
  linarith only [hl]

lemma good_small (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Good (t + 1)) :
    D.Small t 1 ∧ D.Small t 2 ∧ D.Small t 3 ∧ D.Small t 4 := by
  have ha (i) := mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t i).1
  have hb (i) := mul_nonneg (D.unit t 0).1 (D.unit t i).1
  have s₂ := D.small_two he ht h
  have s₄ : D.Small t 4 := by
    apply D.small_of_gap ht
    have hw := D.good_wait he ht h 4 (by decide)
    simp only [waitPay, quitPay] at hw ⊢
    linarith only [hw, D.small_rate ht s₂, he, ha 1, ha 3, hb 2, (D.unit t 0).1]
  have s₁ : D.Small t 1 := by
    apply D.small_of_gap ht
    have hw := D.good_wait he ht h 1 (by decide)
    simp only [waitPay, quitPay] at hw ⊢
    linarith only [hw, D.small_rate ht s₄, he, ha 2, ha 3, hb 4, (D.unit t 0).1]
  refine ⟨s₁, s₂, D.small_of_gap ht _ ?_, s₄⟩
  have hw := D.good_wait he ht h 3 (by decide)
  simp only [waitPay, quitPay] at hw ⊢
  linarith only [hw, D.small_rate ht s₁, D.small_rate ht s₂, D.small_rate ht s₄,
    he, hb 1, hb 2, hb 4, (D.unit t 0).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
