/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Combine

/-! # A forward invariant for grouped visits to marked cuts -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

/-- T is current reach and C is cumulative participation net of debits.
B and z remember reach and net participation at the first mark. E records
the debits since that mark, with all weights measured from the same origin. -/
structure Group (t : ℕ) (T C B z E : ℝ) : Prop where
  reach : 0 ≤ T
  le : T ≤ B
  initial : z + 52 / 1000 * B ≤ 52 / 1000
  cost : 0 ≤ E
  first : T * (6 - D.v t 1) ≤ 412 / 100 * B
  cap : C ≤ z + 155 / 10000 * B
  progress : 65 / 100 * (C - z + E) ≤ T * D.potential t + 11 / 100000 * B + E / 1000
  last :
    C - z + E + T * (D.u t 4 / (399 / 100)) ≤ 4 / 1000 * B + E / 1000 ∨
    T * D.adjusted t ≤ 11 / 10000 * B + 64 / 100 * E ∨
    T * (D.adjusted t + D.u t 4 / (399 / 100)) ≤ 5 / 1000 * B + 64 / 100 * E

def Track (t : ℕ) (T C : ℝ) :=
  (0 ≤ T ∧ C + 52 / 1000 * T ≤ 52 / 1000) ∨ ∃ B z E, D.Group t T C B z E

variable {T C B z E : ℝ}

lemma start_group (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Mark t)
    (hT : 0 ≤ T) (hC : C + 52 / 1000 * T ≤ 52 / 1000) :
    D.Group t T C T C 0 := by
  obtain ⟨ha, hb, _⟩ := D.marked he ht.le h
  have hp := (D.marked_potential he ht.le h).1
  refine ⟨hT, le_rfl, hC, le_rfl, ?_, by linarith, ?_, .inl ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left ha hT]
  · linarith only [mul_le_mul_of_nonneg_left hp hT]
  · linarith only [hT, mul_le_mul_of_nonneg_left hb hT]

lemma pre_mark (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Mark t)
    (G : D.Group t T C B z E) : C ≤ z + 105 / 10000 * B := by
  have hn := G.reach.trans G.le
  have hu := mul_nonneg G.reach (D.before ht.le 4 (.inr (.inr rfl)))
  have hp := mul_le_mul_of_nonneg_left (D.marked_potential he ht.le h).2 G.reach
  rcases G.last with hl | hl | hl
  · linarith only [hl, hu, hn, G.cost]
  · linarith only [hl, hp, hn, G.progress, G.le, G.cost]
  · linarith only [hl, hp, hn, G.progress, G.le, G.cost, hu]

lemma group_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (ha : 1 / 100 ≤ D.v t 1)
    (G : D.Group t T C B z E) :
    D.Group (t + 1) (T * (1 - D.q t)) (C + T * (D.p t 3 - D.debit t)) B z
      (E + T * D.debit t) := by
  have hn := G.reach.trans G.le
  have hd := mul_nonneg G.reach (D.debit_nn ht)
  have hr := mul_nonneg G.reach (D.survive t)
  have hl := (mul_le_of_le_one_right G.reach
    (sub_le_self (1 : ℝ) (show 0 ≤ D.q t from hazard_nonneg ..))).trans G.le
  have hz := add_nonneg G.cost hd
  refine ⟨hr, hl, G.initial, hz, ?_, ?_, ?_, ?_⟩
  · linarith only [G.first, mul_le_mul_of_nonneg_left (D.first_upper ht) G.reach]
  · by_cases h : D.Mark t
    · linarith only [hd, D.pre_mark he ht h G, G.le, hn,
        mul_le_mul_of_nonneg_left (D.marked_rate he ht h) G.reach]
    · linarith only [hd, G.cap, mul_le_mul_of_nonneg_left (D.unmarked he ht h) G.reach]
  · linarith only [G.progress, mul_le_mul_of_nonneg_left (D.combine he ht ha) G.reach]
  · rcases le_or_gt (D.v (t + 1) 2) (1 / 1000) with hx | hx
    · right; left
      unfold adjusted
      linarith only [mul_le_mul_of_nonneg_left hx hr, hl, hn, hz]
    have hw := mul_le_mul_of_nonneg_left (D.four_step he ht hx) G.reach
    have hv := mul_le_mul_of_nonneg_left (D.adjusted_step he ht) G.reach
    have hu := mul_nonneg G.reach (D.before ht.le 4 (.inr (.inr rfl)))
    rcases G.last with g | g | g
    · left; linarith only [g, hw]
    · by_cases h : D.Mark t
      · right; right
        have h₄ := (D.marked he ht.le h).2.1
        linarith only [g, hw, hv, hd, mul_le_mul_of_nonneg_left h₄ G.reach, G.le, hn]
      · right; left
        linarith only [g, hv, hd, mul_le_mul_of_nonneg_left (D.unmarked he ht h) G.reach]
    · right; right; linarith only [g, hw, hv, hd]

lemma track_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) (h : D.Track t T C) :
    D.Track (t + 1) (T * (1 - D.q t)) (C + T * (D.p t 3 - D.debit t)) := by
  have idle (hr : 0 ≤ T) (hc : C + 52 / 1000 * T ≤ 52 / 1000) :
      D.Track (t + 1) (T * (1 - D.q t)) (C + T * (D.p t 3 - D.debit t)) := by
    by_cases hm : D.Mark t
    · have ha := (D.marked he ht.le hm).1
      exact .inr ⟨_, _, _, D.group_step he ht (by linarith only [ha])
        (D.start_group he ht hm hr hc)⟩
    · exact .inl ⟨mul_nonneg hr (D.survive _), by
        linarith only [hc, mul_le_mul_of_nonneg_left (D.unmarked he ht hm) hr,
          mul_nonneg hr (D.debit_nn ht), mul_nonneg hr (show 0 ≤ D.q t from hazard_nonneg ..)]⟩
  rcases h with ⟨hr, hc⟩ | ⟨b, w, e, G⟩
  · exact idle hr hc
  rcases le_or_gt (1 / 100) (D.v t 1) with ha | ha
  · exact .inr ⟨_, _, _, D.group_step he ht ha G⟩
  · apply idle G.reach
    linarith only [G.first, G.initial, G.cap, G.reach, mul_le_mul_of_nonneg_left ha.le G.reach]

lemma track_cap (h : D.Track t T C) : C ≤ 52 / 1000 := by
  rcases h with ⟨hr, hc⟩ | ⟨b, w, e, G⟩
  · linarith only [hr, hc]
  · linarith only [G.initial, G.cap, G.reach, G.le]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
