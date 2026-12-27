/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Group

/-! # Uniform exclusion of every behavioral profile -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

namespace Circuit

variable {δ : ℝ} (D : Circuit δ) {t : ℕ}

lemma track_wrap (T C) : D.Track D.n T C ↔ D.Track 0 T C := by
  have eq (B z E) : D.Group D.n T C B z E ↔ D.Group 0 T C B z E := by
    constructor
    all_goals
      rintro ⟨a, b, c, d, f, g, h, l⟩
      refine ⟨a, b, c, d, ?_, g, ?_, ?_⟩
      · simpa only [D.cv] using f
      · simpa only [potential, D.cv, D.cu] using h
      · simpa only [adjusted, D.cv, D.cu] using l
  simp only [Track, eq]

/-- The largest net payment compatible with every prefix arriving at this cut. -/
def bounds (t : ℕ) : Set ℝ :=
  {r | ∃ T C : ℝ, 0 < T ∧ D.Track t T C ∧ r = (52 / 1000 - C) / T}

lemma initial_bound (t) : 52 / 1000 ∈ D.bounds t :=
  ⟨1, 0, one_pos, .inl ⟨zero_le_one, by norm_num⟩, by norm_num⟩

lemma below (t) : BddBelow (D.bounds t) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨T, C, hT, h, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (D.track_cap h)) hT.le

lemma inf_step (he : δ ≤ 1 / 10 ^ 30) (ht : t < D.n) :
    D.p t 3 - D.debit t + (1 - D.q t) * sInf (D.bounds (t + 1)) ≤ sInf (D.bounds t) := by
  apply le_csInf ⟨_, D.initial_bound t⟩
  rintro _ ⟨T, C, hT, h, rfl⟩
  apply (le_div_iff₀ hT).mpr
  have hg := D.track_step he ht h
  rcases (D.survive t).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, add_zero]
    linarith only [D.track_cap hg]
  have hl := mul_pos hT hp
  have hb := csInf_le (D.below (t + 1))
    (show (52 / 1000 - (C + T * (D.p t 3 - D.debit t))) / (T * (1 - D.q t)) ∈
      D.bounds (t + 1) from ⟨_, _, hl, hg, rfl⟩)
  linarith only [(le_div_iff₀ hl).mp hb]

theorem participation (he : δ ≤ 1 / 10 ^ 30) :
    D.Participation (fun t => sInf (D.bounds t) + D.offset t) := by
  constructor
  · simp only [bounds, D.track_wrap, offset, bank, d, D.cu, D.cv]
  · intro t ht
    linarith only [csInf_le (D.below t) (D.initial_bound t), D.offset_upper he ht]
  · intro t ht
    have h := D.inf_step he ht
    unfold debit at h
    linarith only [h]

include D in
theorem impossible (he : δ ≤ 1 / 10 ^ 30) : False :=
  D.participation_impossible (by linarith only [he]) (D.participation he)

end Circuit

theorem no_period {δ : ℝ} (he : δ ≤ 1 / 10 ^ 30) {n x v u}
    (h : PeriodTest fiveGame δ n x v u) : False := (circuitOf h).impossible he

end Counterexample

theorem five_finite : FiveFinite :=
  ⟨1 / 10 ^ 30, by norm_num, by
    rintro ⟨n, x, v, u, h⟩
    exact Counterexample.no_period le_rfl h⟩

/-- Exclusion at a concrete tolerance in the uniform subgame convention. -/
theorem five_behavioral :
    ¬ ∃ σ, IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame (1 / (6 * 10 ^ 30)) σ := by
  rintro ⟨σ, hs⟩
  obtain ⟨N, H⟩ := uniformTail_of_spe hs
  obtain ⟨p, x, v, u, ht⟩ := period_of_uniform_tail H (by norm_num) (by norm_num)
  exact Counterexample.no_period (by norm_num) ht

theorem contingent_five : ContingentFiveStmt :=
  contingent_five_of_exclusion (by norm_num) five_behavioral


end Uniform.Frontier.CardozoQuittingSPE2026
