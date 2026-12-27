/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Scaled

/-! # The strict alternative for the singleton payoff matrix -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter Topology

structure Weights (Q : QuittingGame I) (v : I → ℝ) : Prop where
  pos : ∀ i ∈ hurt Q, 0 < v i
  zero : ∀ i ∉ hurt Q, v i = 0
  nonneg : ∀ i ∈ hurt Q, 0 ≤ linearGain Q v i
  strict : ∃ i ∈ hurt Q, 0 < linearGain Q v i

theorem stationary_or_weights [Nontrivial I] (Q : QuittingGame I)
    (hn : ∀ i : I, ∃ j ∈ hurt Q, j ≠ i) :
    PeriodicExistence Q ∨ ∃ v, Weights Q v := by
  classical
  rcases stationary_or_bounded Q with he | h
  · exact .inl he
  obtain ⟨C, τ, x, v, ht, H, hv⟩ := samples h hn
  have hsq (a : ℝ) : Tendsto (fun n => a * τ n ^ 2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).const_mul a
  have hsmall : ∀ᶠ n in atTop, errorFactor Q C * τ n < 1 :=
    (show Tendsto (fun n => errorFactor Q C * τ n) atTop (𝓝 0) by
      simpa using ht.const_mul (errorFactor Q C)).eventually (gt_mem_nhds zero_lt_one)
  have hq : ∀ᶠ n in atTop, C * τ n ^ 2 < 1 :=
    (hsq C).eventually (gt_mem_nhds zero_lt_one)
  have hg (i) : Tendsto (fun n => linearGain Q (scaled (x n) (τ n)) i +
      errorFactor Q C * τ n ^ 2) atTop (𝓝 (linearGain Q v i)) := by
    have hc : Continuous fun u => linearGain Q u i := by unfold linearGain; fun_prop
    simpa using (hc.continuousAt.tendsto.comp hv).add (hsq (errorFactor Q C))
  by_cases hs : ∃ i ∈ hurt Q, 0 < linearGain Q v i
  · right
    refine ⟨v, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, hs⟩
    · refine zero_lt_one.trans_le (ge_of_tendsto (tendsto_pi_nhds.mp hv i) ?_)
      filter_upwards with n
      have hp := (H n).pos
      exact (one_le_div (by positivity : 0 < τ n ^ 2)).mpr ((H n).core i hi).1
    · apply tendsto_nhds_unique (tendsto_pi_nhds.mp hv i)
      apply (hsq 1).congr'
      filter_upwards [hsmall] with n hu
      change 1 * τ n ^ 2 = quitRate (x n) i / τ n ^ 2
      have hp := (H n).pos
      rw [(H n).rest_eq i hi hu, eq_div_iff (by positivity)]
      ring
    · apply ge_of_tendsto (hg i)
      filter_upwards [hq] with n hu
      have hl := ((rate_le_hazard Q (x n) i).trans (H n).bound).trans_lt hu
      have hnn := mul_nonneg (div_nonneg (show 0 ≤ rivalRate Q (x n) i from hazard_nonneg ..)
        (sq_nonneg (τ n))) (sub_nonneg.mpr (((H n).core i hi).2 hl))
      linarith only [hnn, (abs_le.mp ((H n).error i)).2]
  left
  intro ε he
  have hp : 0 < ε / 4 := by positivity
  have hall : ∀ᶠ n in atTop, ∀ i ∈ hurt Q, linearGain Q (scaled (x n) (τ n)) i +
      errorFactor Q C * τ n ^ 2 ≤ ε / 4 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ hurt Q
    · have hl : linearGain Q v i ≤ 0 := le_of_not_gt fun hu => hs ⟨i, hi, hu⟩
      filter_upwards [(hg i).eventually (gt_mem_nhds (hl.trans_lt hp))] with n hu _
      exact le_of_lt hu
    · exact Eventually.of_forall fun _ hi' => (hi hi').elim
  obtain ⟨n, h₁, h₂, h₃, h₄, h₅⟩ := (hall.and (hq.and (hsmall.and
    ((ht.eventually (gt_mem_nhds hp)).and
      ((hsq (2 * Q.toStochasticGame.payoffBound)).eventually (gt_mem_nhds hp)))))).exists
  have ht' := (H n).pos
  have hm (i) : 0 < rivalRate Q (x n) i := lt_of_lt_of_le (by positivity) ((H n).rival i)
  obtain ⟨i⟩ := ‹Nontrivial I›.to_nonempty
  exact ⟨1, stationaryProfile none (x n), ⟨by decide, fun _ _ _ _ _ => rfl⟩,
    stationary_of_receipts Q _ he hm ((hm i).trans_le (rival_le_hazard ..))
      ((H n).small_regret he (le_of_lt h₄) h₂ h₃ (le_of_lt h₅) h₁)⟩


end Uniform.Frontier.CardozoQuittingSPE2026
