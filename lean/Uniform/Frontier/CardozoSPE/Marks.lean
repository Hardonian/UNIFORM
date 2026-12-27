/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Corner

/-! # Payoff bounds at marked cuts -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma first_upper (ht : t < D.n) :
    D.v t 1 ≤ 6 * D.q t + (1 - D.q t) * D.v (t + 1) 1 := by
  rw [D.paid ht 1]
  apply add_le_add _ le_rfl
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have hm (i) (hi : i ≠ 0) : D.p t i ≤ D.m t := D.rival_bound t i hi
  have ha (i) (hi : i ≠ 0) := mul_le_mul_of_nonneg_left (hm i hi)
    (mul_nonneg (h 1) (h 0))
  have hb := mul_nonneg (D.unit t 1).1 (mul_nonneg (h 0) (D.m_nn t))
  rw [D.joint_m]
  simp only [forecast, waitPay, quitPay]
  linarith only [ha 2 (by decide), ha 3 (by decide), hb, (D.unit t 0).1,
    mul_nonneg (mul_nonneg (h 1) (h 0)) (D.unit t 4).1, mul_nonneg (D.unit t 1).1 (D.unit t 0).1]

lemma support (ht : t ≤ D.n) :
    191 / 100 ≤ D.u t 1 + 3 / 4 * D.u t 3 + 4 / 3 * D.u t 4 := by
  have hh := D.lower (fun s => D.u s 1 + 3 / 4 * D.u s 3 + 4 / 3 * D.u s 4 - 191 / 100)
    (by rw [D.cu]) (by
      intro s hs
      have h₁ := D.waited hs 1 (.inl rfl)
      have h₃ := D.waited hs 3 (.inr (.inl rfl))
      have h₄ := D.waited hs 4 (.inr (.inr rfl))
      simp only [waitPay] at h₁ h₃ h₄
      have hm := D.union_bound s
      change D.m s ≤ D.p s 1 + D.p s 2 + D.p s 3 + D.p s 4 at hm
      have hn := sub_nonneg.mpr (D.unit s 0).2
      have ha (i) := mul_nonneg hn (D.unit s i).1
      linarith only [h₁, h₃, h₄, D.joint_m s, mul_le_mul_of_nonneg_left hm hn,
        ha 1, ha 2, ha 3, ha 4, (D.unit s 0).1])
  exact sub_nonneg.mp (hh t ht)

def Mark (t : ℕ) := D.v t 3 ≤ 1 / 1000

lemma marked (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (h : D.Mark t) :
    188 / 100 ≤ D.v t 1 ∧ D.u t 4 ≤ 151 / 10000 ∧ D.u t 3 ≤ 11 / 10000 := by
  have ha := D.corner he ht h
  have hb (i) : D.u t i - D.v t i ≤ δ := (D.atCut ht i).2
  unfold Mark at h
  refine ⟨?_, ?_, ?_⟩ <;> linarith [D.support ht, hb 1, hb 3, hb 4]

lemma wait_four_charge (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) :
    399 / 100 * D.p t 3 + (1 - D.q t) * D.u (t + 1) 4 ≤ D.u t 4 + D.p t 2 := by
  have hw := D.waited ht 4 (.inr (.inr rfl))
  simp only [waitPay] at hw
  linarith only [hw, mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t 3).1,
    (D.unit t 0).1, (D.unit t 3).1, mul_nonneg (D.unit t 0).1 (D.unit t 2).1,
    mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.unit t 1).1]

lemma marked_rate (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Mark t) :
    D.p t 3 ≤ 45 / 10000 := by
  obtain ⟨h₁, h₄, h₃⟩ := D.marked he ht.le h
  rcases le_or_gt (D.p t 2) (1 / 1000) with hl | hl
  · linarith only [D.wait_four_charge he ht, h₄, hl,
      mul_nonneg (D.survive t) (D.before ht 4 (.inr (.inr rfl)))]
  have h₂ : D.v (t + 1) 2 < 8 / 10000 := by
    by_contra! hn
    linarith only [D.zone_two he ht hn, hl, D.bill_le he ht]
  have hp := D.stop ht 3
  simp only [quitPay] at hp
  have hg := D.zone_one he ht (by linarith only [h₁])
  linarith only [D.change_two he ht, D.beta he ht.le, D.bill_le he ht, hp, h₃, hg,
    h₂, D.peak_bound he ht, (D.unit t 0).1, (D.unit t 4).1,
    mul_le_mul_of_nonneg_right (D.peak_bound he ht).le (D.unit t 4).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
