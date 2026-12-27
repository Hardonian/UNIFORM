/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Ledger

/-! # Preservation of the backward estimates -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

variable {L H : ℝ}

lemma ledger_extra (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (A : D.Ledger (t + 1) L H) :
    H + D.p t 0 ≤ 111 / 1000000 + D.v t 3 / 19 + max 0 (1 / 1000 - D.v t 2) +
      100000000 * D.expense t (L + D.q t) := by
  have hz := D.ledger_zone he ht A
  have hb := D.bill_nn ht
  have hu := D.ordinary_lower ht.le 3 (.inr (.inl rfl))
  have ha := le_max_left (0 : ℝ) (1 / 1000 - D.v t 2)
  have hd := le_max_right (0 : ℝ) (1 / 1000 - D.v t 2)
  have hx := (D.expense_bounds he ht A.length (by linarith [A.limit])).1
  rw [D.expense_next]
  rcases le_or_gt (D.v t 1) (11 / 100000) with hy | hy
  · have h := D.ledger_first he ht A
    rw [D.expense_next] at h
    linarith only [h, hy, hu, ha, hb, hx, D.nonneg_delta]
  have h₁ := D.zone_one he ht hy
  have h₄ := (D.zone_four he ht hz).1
  have grow (hs : D.v (t + 1) 2 ≤ 18 / 10000) :
      D.v t 2 ≤ D.v (t + 1) 2 + 60000 * D.bill t := by
    linarith only [D.change_two he ht, h₁, h₄, D.zone_zero he ht hz hs, hb, (D.unit t 3).1]
  rcases lt_or_ge (D.v (t + 1) 2) (8 / 10000) with hl | hl
  · have hs : D.v (t + 1) 2 ≤ 18 / 10000 := by linarith only [hl]
    linarith only [A.total, grow hs, hl, hd, hb, hu, he, D.zone_zero he ht hz hs]
  have h₂ := D.zone_two he ht hl
  have h₃ := (D.change_three he ht hz.1).1
  have hm : max 0 (1 / 1000 - D.v (t + 1) 2) ≤ max 0 (1 / 1000 - D.v t 2) +
      60000 * D.bill t := by
    refine max_le (by linarith only [hb, ha]) ?_
    rcases le_or_gt (D.v (t + 1) 2) (18 / 10000) with hs | hs
    · linarith only [grow hs, hd]
    · linarith only [hs, hb, ha]
  linarith only [A.extra, h₁, h₂, h₃, hb, hm]

lemma ledger_total (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (A : D.Ledger (t + 1) L H) :
    H + D.p t 0 ≤ 24 / 100000 + 100000000 * D.expense t (L + D.q t) := by
  have hz := D.ledger_zone he ht A
  have hb := D.bill_nn ht
  have hx := D.expense_bounds he ht A.length (by linarith [A.limit])
  have hg := D.ledger_third he ht A
  rw [D.expense_next] at hg ⊢
  rcases le_or_gt (D.v (t + 1) 2) (18 / 10000) with hs | hs
  · linarith only [A.total, D.zone_zero he ht hz hs, hb]
  rcases le_or_gt (D.v t 1) (11 / 100000) with hy | hy
  · have h := D.ledger_first he ht A
    rw [D.expense_next] at h
    linarith only [h, hy, hx.1, D.nonneg_delta, hb]
  have ha := A.extra
  rw [max_eq_left (by linarith only [hs] : 1 / 1000 - D.v (t + 1) 2 ≤ 0)] at ha
  linarith only [ha, hg, D.zone_one he ht hy, D.zone_two he ht (by linarith only [hs]),
    (D.change_three he ht hz.1).1, hx.2, D.bill_le he ht, hb]

lemma ledger_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (A : D.Ledger (t + 1) L H) :
    D.Ledger t (L + D.q t) (H + D.p t 0) := by
  have hz := D.ledger_zone he ht A
  have hb := D.bill_nn ht
  have hr := D.room_next he ht hz L H
  have hl := add_nonneg A.length (show 0 ≤ D.q t from hazard_nonneg ..)
  have hl' : L + D.q t ≤ 3 := by
    linarith only [A.limit, (show D.q t ≤ 1 from hazard_le_one ..)]
  have hx := D.expense_bounds he ht.le hl hl'
  have h₄ := (D.zone_four he ht hz).1
  have hp : 0 ≤ D.room t (L + D.q t) (H + D.p t 0) := by
    linarith only [hr, A.credit, (D.unit t 1).1, (D.unit t 2).1]
  have hy : D.v t 2 ≤ 101 / 100 - 9 / 10 * (L + D.q t) +
      2 * D.room t (L + D.q t) (H + D.p t 0) + 4 * (H + D.p t 0) +
      10000000 * D.expense t (L + D.q t) := by
    have hm := D.union_bound t
    change D.m t ≤ D.p t 1 + D.p t 2 + D.p t 3 + D.p t 4 at hm
    have hq : D.q t ≤ D.p t 0 + D.m t := by
      rw [D.joint_m]
      linarith only [mul_nonneg (D.unit t 0).1 (D.m_nn t)]
    linarith only [hq, hm, D.change_two he ht, hr, h₄, hb, A.second, D.expense_next t L,
      (D.unit t 0).1, (D.unit t 1).1, (D.unit t 2).1, (D.unit t 3).1]
  have hH := D.ledger_total he ht A
  refine ⟨hl, ?_, hH, D.ledger_first he ht A, D.ledger_extra he ht A, hp,
    D.ledger_third he ht A, ?_, hy⟩
  · unfold room at hy
    linarith only [hy, hH, hx.2, he, D.beta he ht.le, D.ordinary_lower ht.le 3 (.inr (.inl rfl))]
  · have hm := D.loss_four he ht
    rcases min_choice (D.v (t + 1) 4) (15 / 1000) with h | h
    · rw [h] at hm
      linarith only [hm, A.fourth, hr, D.expense_next t L, hb, (D.unit t 1).1, (D.unit t 2).1]
    · rw [h] at hm
      linarith only [hm, hr, A.credit, D.expense_next t L, hb, (D.unit t 1).1, (D.unit t 2).1,
        (D.expense_bounds he ht A.length (by linarith [A.limit])).1, D.nonneg_delta]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
