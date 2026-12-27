/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Accounts

/-! # Bounds on participation from a positive second continuation value -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma cover_two (he : δ ≤ 1 / 10 ^ 15) (h : ∀ t ≤ D.n, 1 / 100 ≤ D.v t 2) :
    D.Covers 2 := by
  apply D.covers_of_gap
  intro t ht
  have ha := D.opponents_wait ht he
  have hb : 1 / 200 ≤ (1 - D.p t 0) * D.v (t + 1) 2 + D.p t 0 / 200 := by
    linarith only [mul_le_mul_of_nonneg_left (h _ ht) (sub_nonneg.mpr (D.unit t 0).2),
      (D.unit t 0).2]
  have hw := D.wait ht 2
  simp only [waitPay, quitPay] at hw ⊢
  linarith only [hw, mul_le_mul ha hb (by norm_num) (by linarith : 0 ≤
    (1 - D.p t 1) * (1 - D.p t 3) * (1 - D.p t 4))]

lemma four_bound (h : D.Covers 2) (he : δ ≤ 1 / 10 ^ 15) :
    ∀ t ≤ D.n, 1 / 5 ≤ D.u t 4 := by
  have hb := D.lower (fun t => 4 * D.u t 4 - D.v t 1 + 1200000 * D.d t 2 - 1)
    (by simp only [d, D.cu, D.cv]) (by
      intro t ht
      have hh := (all_columns _ (D.unit t)).2.1
      rw [← D.joint] at hh
      linarith only [hh, D.waited ht 4 (.inr (.inr rfl)), D.paid ht 1, h t ht])
  intro t ht
  have hd := D.atCut ht 1
  unfold d at hd
  linarith only [hb t ht, hd.2, D.before ht 1 (.inl rfl), he, (D.atCut ht 2).2]

lemma cover_four (h : D.Covers 2) (he : δ ≤ 1 / 10 ^ 15) : D.Covers 4 := by
  apply D.covers_of_gap
  intro t ht
  change _ ≤ _ - D.p t 0
  have hw := D.wait_floor ht 4 (.inr (.inr rfl))
  simp only [waitPay] at hw
  have ha (i) := mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t i).1
  linarith only [hw, D.four_bound h he t ht.le, ha 1, ha 3, D.tiny h ht, he,
    mul_nonneg (D.unit t 0).1 (D.unit t 2).1]

lemma one_bound (h : D.Covers 2) (g : D.Covers 4) (he : δ ≤ 1 / 10 ^ 15) :
    ∀ t ≤ D.n, 1 / 15 ≤ D.u t 1 := by
  have hb := D.lower (fun t => 12 * D.u t 1 - D.v t 3 +
      4000000 * (D.d t 2 + D.d t 4) - 1)
    (by simp only [d, D.cu, D.cv]) (by
      intro t ht
      have hh := (all_columns _ (D.unit t)).2.2.1
      rw [← D.joint] at hh
      linarith only [hh, D.waited ht 1 (.inl rfl), D.paid ht 3, h t ht, g t ht])
  intro t ht
  have hd := D.atCut ht 3
  unfold d at hd
  linarith only [hb t ht, hd.2, D.before ht 3 (.inr (.inl rfl)), he, (D.atCut ht 2).2,
    (D.atCut ht 4).2]

lemma cover_one (h : D.Covers 2) (g : D.Covers 4) (he : δ ≤ 1 / 10 ^ 15) :
    D.Covers 1 := by
  apply D.covers_of_gap
  intro t ht
  change _ ≤ _ - D.p t 0
  have hw := D.wait_floor ht 1 (.inl rfl)
  simp only [waitPay] at hw
  have ha (i) := mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t i).1
  linarith only [hw, D.one_bound h g he t ht.le, ha 2, ha 3, D.tiny g ht, he,
    mul_nonneg (D.unit t 0).1 (D.unit t 4).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
