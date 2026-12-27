/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Zone

/-! # Bounds for a string read in backward order -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

def expense (t : ℕ) (L : ℝ) := D.bank t + δ + 6 * δ * L

def room (t : ℕ) (L H : ℝ) :=
  1 / 1000 + 20 * H - D.v t 3 + 10000000 * D.expense t L

structure Ledger (t : ℕ) (L H : ℝ) : Prop where
  length : 0 ≤ L
  limit : L ≤ 2
  total : H ≤ 24 / 100000 + 100000000 * D.expense t L
  first : H ≤ D.v t 1 + 1000000 * D.expense t L
  extra : H ≤ 111 / 1000000 + D.v t 3 / 19 + max 0 (1 / 1000 - D.v t 2) +
    100000000 * D.expense t L
  credit : 0 ≤ D.room t L H
  third : D.v t 3 ≤ 16 / 10000 + 1000000000 * D.expense t L
  fourth : 15 / 1000 - 11 / 10 * D.room t L H - 10000000 * D.expense t L ≤ D.v t 4
  second : D.v t 2 ≤ 101 / 100 - 9 / 10 * L + 2 * D.room t L H + 4 * H +
    10000000 * D.expense t L

variable {L H : ℝ}

lemma expense_bounds (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (hl : 0 ≤ L) (hu : L ≤ 3) :
    δ ≤ D.expense t L ∧ D.expense t L ≤ 1 / 10 ^ 27 := by
  unfold expense
  constructor <;> linarith only [D.bank_bounds ht, mul_nonneg D.nonneg_delta hl,
    mul_le_mul_of_nonneg_left hu D.nonneg_delta, he]

lemma ledger_start (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n)
    (ha : D.v t 3 ≤ 1 / 1000) (hb : 15 / 1000 ≤ D.v t 4) : D.Ledger t 0 0 := by
  have h := (D.expense_bounds he ht le_rfl (by norm_num)).1
  have hn := D.nonneg_delta
  have hp : 0 ≤ D.room t 0 0 := by unfold room; linarith
  refine ⟨le_rfl, by norm_num, by linarith, ?_, ?_, hp, by linarith, by linarith, ?_⟩
  · linarith [D.ordinary_lower ht 1 (.inl rfl)]
  · linarith [D.ordinary_lower ht 3 (.inr (.inl rfl)), le_max_left 0 (1 / 1000 - D.v t 2)]
  · linarith [D.ceiling_two ht]

lemma ledger_zone (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (A : D.Ledger t L H) : D.Zone t := by
  have h := (D.expense_bounds he ht A.length (by linarith [A.limit])).2
  have hh := A.total
  have hp := A.fourth
  unfold room at hp
  exact ⟨by linarith [A.third], by linarith [D.ordinary_lower ht 3 (.inr (.inl rfl))]⟩

lemma expense_next (t L) : D.expense t (L + D.q t) = D.expense (t + 1) L + D.bill t := by
  unfold expense bill; ring

lemma room_next (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (hz : D.Zone (t + 1)) (L H) :
    D.room (t + 1) L H + 99 / 100 * (D.p t 1 + D.p t 2) ≤
      D.room t (L + D.q t) (H + D.p t 0) := by
  unfold room
  rw [D.expense_next]
  linarith only [(D.change_three he ht hz.1).2, (D.zone_four he ht hz).1, D.bill_nn ht]

lemma ledger_first (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (A : D.Ledger (t + 1) L H) :
    H + D.p t 0 ≤ D.v t 1 + 1000000 * D.expense t (L + D.q t) := by
  have hz := D.ledger_zone he ht A
  rw [D.expense_next]
  have hb := D.rise_one he ht
  have hx := (D.expense_bounds he ht A.length (by linarith [A.limit])).2
  rcases le_total (D.v (t + 1) 1) 1 with hi | hi
  · rw [min_eq_left hi] at hb
    linarith only [A.first, hb, (D.zone_four he ht hz).1, D.bill_nn ht]
  · rw [min_eq_right hi] at hb
    linarith only [A.total, hx, hb, (D.zone_four he ht hz).1, D.bill_nn ht]

lemma ledger_third (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (A : D.Ledger (t + 1) L H) :
    D.v t 3 ≤ 16 / 10000 + 1000000000 * D.expense t (L + D.q t) := by
  have hz := D.ledger_zone he ht A
  have he' := (D.expense_bounds he ht A.length (by linarith [A.limit])).1
  have hb := D.bill_nn ht
  have hr := D.room_next he ht hz L H
  have hc := A.credit
  have hf := D.ledger_first he ht A
  unfold room at hr hc
  rw [D.expense_next] at hr hf ⊢
  rcases le_or_gt (D.v t 3) (1 / 1000) with h | h
  · linarith only [h, hb, he', D.nonneg_delta]
  rcases D.zone_low he ht hz h with hi | hi
  · linarith only [hf, hi, hr, hc, hb, he', D.nonneg_delta, (D.unit t 1).1, (D.unit t 2).1]
  · linarith only [hi, A.third, (D.change_three he ht hz.1).2, (D.zone_four he ht hz).1,
      hb, (D.unit t 1).1, (D.unit t 2).1]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
