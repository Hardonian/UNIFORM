/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Propagation

/-! # A backward string cannot have bounded total hazard -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma to_start (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) {L H} (A : D.Ledger t L H) :
    ∃ L' H', D.Ledger 0 L' H' ∧ L + ∑ k ∈ Finset.range t, D.q k ≤ L' := by
  induction t generalizing L H with
  | zero => exact ⟨L, H, A, by simp⟩
  | succ t ih =>
    obtain ⟨a, b, h, hu⟩ := ih (Nat.le_of_succ_le ht) (D.ledger_step he ht A)
    exact ⟨a, b, h, by rw [Finset.sum_range_succ]; linarith only [hu]⟩

lemma wrap {L H} (h : D.Ledger 0 L H) : D.Ledger D.n L H := by
  obtain ⟨ha, hb, hc, hd, hf, hg, hi, hj, hk⟩ := h
  have h₁ : D.expense D.n L = D.expense 0 L := by simp only [expense, bank, d, D.cu, D.cv]
  have h₂ : D.room D.n L H = D.room 0 L H := by rw [room, h₁, D.cv]; rfl
  exact ⟨ha, hb, by rw [h₁]; exact hc, by rw [h₁, D.cv]; exact hd,
    by rw [h₁, D.cv]; exact hf, by rw [h₂]; exact hg, by rw [h₁, D.cv]; exact hi,
    by rw [h₂, h₁, D.cv]; exact hj, by rw [h₂, h₁, D.cv]; exact hk⟩

/-- Appendix C, Lemma 10. The accumulated charge is bounded by the slack at
the endpoints and six times the slack bound per unit of total hazard. -/
theorem corner (he : δ ≤ 1 / 10 ^ 30) (ht : t ≤ D.n) (h₃ : D.v t 3 ≤ 1 / 1000) :
    D.v t 4 < 15 / 1000 := by
  by_contra! h₄
  obtain ⟨a, b, ha, _⟩ := D.to_start he ht (D.ledger_start he ht h₃ h₄)
  let S := {L | ∃ H, D.Ledger 0 L H}
  have hn : S.Nonempty := ⟨a, b, ha⟩
  have hb : BddAbove S := ⟨2, fun _ ⟨_, h⟩ => h.limit⟩
  have hs : sSup S ≤ sSup S - ∑ k ∈ Finset.range D.n, D.q k := by
    apply csSup_le hn
    rintro L ⟨H, h⟩
    obtain ⟨L', H', hh, hg⟩ := D.to_start he le_rfl (D.wrap h)
    exact le_sub_iff_add_le.mpr (hg.trans (le_csSup hb (show L' ∈ S from ⟨H', hh⟩)))
  obtain ⟨k, hk, hq⟩ := D.exit 0
  have hp : 0 < ∑ j ∈ Finset.range D.n, D.q j :=
    Finset.sum_pos' (fun _ _ => hazard_nonneg ..)
      ⟨k, Finset.mem_range.mpr hk, hq.trans_le (rival_le_hazard ..)⟩
  linarith only [hs, hp]

end Circuit

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
