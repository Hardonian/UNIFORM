/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Marks

/-! # Accounting for participation away from marks -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def offset (s) :=
  165 / 10000 * (101 / 100 - D.v s 0) + 10 ^ 11 * (D.bank s + 6 * δ)

def debit (s) := D.offset s - (1 - D.q s) * D.offset (s + 1)

lemma offset_upper (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) : D.offset t ≤ 17 / 1000 := by
  unfold offset
  linarith only [D.zero_lower he ht, (D.bank_bounds ht).2, he]

lemma collision_charge (t) :
    forecast (D.p t) 0 0 + 1000000 * D.p t 3 * D.p t 4 ≤ 101 / 100 * D.q t := by
  have hm := D.m_le t
  have h₀ := mul_nonneg (D.unit t 0).1 (sub_nonneg.mpr hm)
  have h₁ := mul_nonneg (sub_nonneg.mpr (D.unit t 0).2) (D.m_nn t)
  rw [D.joint_m]
  unfold m at *
  simp only [forecast, waitPay, quitPay]
  linarith only [h₀, h₁]

lemma debit_floor (ht : t < D.n) :
    16500 * D.p t 3 * D.p t 4 + 10 ^ 11 * D.bill t ≤ D.debit t := by
  have hn := mul_nonneg (show 0 ≤ D.q t from hazard_nonneg ..) (D.bank_bounds ht).1
  unfold debit offset bill
  linarith only [D.collision_charge t, D.paid ht 0, hn]

lemma debit_bill (ht : t < D.n) : 10 ^ 11 * D.bill t ≤ D.debit t := by
  linarith only [D.debit_floor ht, mul_nonneg (D.unit t 3).1 (D.unit t 4).1]

lemma debit_nn (ht : t < D.n) : 0 ≤ D.debit t := by
  linarith only [D.debit_bill ht, D.bill_nn ht]

lemma unmarked (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : ¬D.Mark t) :
    D.p t 3 ≤ 61 / 100 * D.debit t := by
  rcases le_or_gt (1 / 10000) (D.p t 4) with hg | hg
  · linarith only [D.debit_floor ht, mul_le_mul_of_nonneg_left hg (D.unit t 3).1,
      D.bill_nn ht, (D.unit t 3).1]
  have hx : 1 / 1000 < D.v t 3 := lt_of_not_ge h
  have hh : 1 / 10000 ≤ D.u t 3 - quitPay (D.p t) 3 := by
    simp only [quitPay]
    linarith only [hg, hx, D.peak_bound he ht, (D.slack t ht 3).1,
      mul_nonneg (D.unit t 0).1 (D.unit t 4).1]
  linarith only [D.debit_bill ht, D.bill_cap ht 3, D.bill_nn ht,
    mul_le_mul_of_nonneg_left hh (D.unit t 3).1]

def adjusted (s) := D.v s 2 + 1 / 100000

lemma adjusted_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) :
    (1 - D.q t) * D.adjusted (t + 1) ≤ D.adjusted t + D.p t 3 + D.debit t / 1000 := by
  let O := (1 - D.p t 1) * (1 - D.p t 3) * (1 - D.p t 4)
  have h (i) := sub_nonneg.mpr (D.unit t i).2
  have ho : 0 ≤ O := mul_nonneg (mul_nonneg (h 1) (h 3)) (h 4)
  have hn : 0 ≤ D.adjusted (t + 1) := by unfold adjusted; linarith only [D.beta he ht]
  have hw := (abs_le.mp (D.toll he ht 2)).1
  simp only [waitPay] at hw
  have ha (i) := mul_nonneg (h 0) (D.unit t i).1
  have hJ : 1 - D.q t ≤ (1 - D.p t 0) * O := by
    rw [D.joint, exitMass, sub_sub_cancel]
    have hl := mul_le_of_le_one_right ho (sub_le_self 1 (D.unit t 2).1)
    unfold O at *
    unfold waitAll
    linarith only [mul_le_mul_of_nonneg_left hl (h 0)]
  have hl : (1 - D.p t 0) * O ≤ 1 := by
    unfold O
    rw [← mul_assoc, ← mul_assoc]
    exact (D.product_bounds t 1 3 4).2.1
  apply (mul_le_mul_of_nonneg_right hJ hn).trans
  have hb := mul_nonneg ho (D.unit t 0).1
  unfold O adjusted at *
  linarith only [hw, ha 1, ha 4, hb, hl, D.debit_bill ht, D.bill_nn ht, (D.unit t 0).1,
    mul_nonneg (D.unit t 0).1 (D.unit t 3).1]

lemma four_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hx : 1 / 1000 < D.v (t + 1) 2) :
    D.p t 3 + (1 - D.q t) * (D.u (t + 1) 4 / (399 / 100)) ≤
      D.u t 4 / (399 / 100) + D.debit t / 1000 := by
  linarith only [D.wait_four_charge he ht, D.zone_two he ht (by linarith only [hx]),
    D.debit_bill ht, D.bill_nn ht]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
