/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Rates

/-! # Scaled stationary inequalities for the remaining players -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Set Filter Topology

def hurt (Q : QuittingGame I) : Set I := {i | ∃ j, gain Q i j < 0}

def linearGain (Q : QuittingGame I) (v : I → ℝ) (i : I) := ∑ j, v j * gain Q i j

def errorFactor (Q : QuittingGame I) (C : ℝ) :=
  ((Fintype.card I : ℝ) * (4 * Q.toStochasticGame.payoffBound) +
    2 * Q.toStochasticGame.payoffBound) * C ^ 2

variable {x : QuitRow I} {C t : ℝ}

lemma payment_error (i : I) (hm : 0 < rivalRate Q x i)
    (hq : hazard Q.toStochasticGame none x ≤ C * t ^ 2) :
    |rivalRate Q x i * (passPay Q x i - stopPay Q x i) - linearGain Q (quitRate x) i| ≤
      errorFactor Q C * t ^ 4 := by
  let B := Q.toStochasticGame.payoffBound
  let m := rivalRate Q x i
  let q := hazard Q.toStochasticGame none x
  let A := (Fintype.card I : ℝ) * (4 * B)
  have hb : 0 ≤ B := Q.toStochasticGame.payoffBound_nonneg
  have hmq : m ≤ q := rival_le_hazard Q x i
  have ha := expansion Q i (soloRow x i false)
  have hsum : (∑ j, quitRate (soloRow x i false) j * gain Q i j) =
      linearGain Q (quitRate x) i := by
    apply Finset.sum_congr rfl
    intro j _
    rw [waiting_rate]
    split
    · subst j; rw [gain_self, mul_zero, mul_zero]
    · rfl
  have hval : excess Q (soloRow x i false) i = m * (passPay Q x i - soloValue Q i i) := by
    rw [excess, advance, mul_sub, passPay, show m = rivalRate Q x i from rfl,
      mul_div_cancel₀ _ hm.ne']
    unfold rivalRate
    ring
  rw [hsum, hval] at ha
  have h₁ := ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le
    (hmq.trans hq) 2) (by positivity))
  have h₂ : |m * (stopPay Q x i - soloValue Q i i)| ≤
      2 * B * (C * t ^ 2) ^ 2 := by
    rw [abs_mul, abs_of_pos hm]
    calc
      _ ≤ (C * t ^ 2) * (2 * B * (C * t ^ 2)) :=
        mul_le_mul (hmq.trans hq) ((stop_gap Q x i).trans
          (mul_le_mul_of_nonneg_left hq (by positivity))) (abs_nonneg _)
          (hm.le.trans (hmq.trans hq))
      _ = _ := by ring
  change |m * _ - _| ≤ (A + 2 * B) * C ^ 2 * t ^ 4
  unfold A B at *
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1, (abs_le.mp h₂).2]

structure Sample (Q : QuittingGame I) (C t : ℝ) (x : QuitRow I) : Prop where
  pos : 0 < t
  bound : hazard Q.toStochasticGame none x ≤ C * t ^ 2
  rival : ∀ i, t ^ 2 ≤ rivalRate Q x i
  core : ∀ i ∈ hurt Q, t ^ 2 ≤ quitRate x i ∧
    (quitRate x i < 1 → stopPay Q x i ≤ passPay Q x i)
  rest : ∀ i ∉ hurt Q, t ^ 4 ≤ quitRate x i ∧
    (t ^ 4 < quitRate x i → passPay Q x i + t ≤ stopPay Q x i) ∧
    (quitRate x i < 1 → stopPay Q x i ≤ passPay Q x i + t)

def scaled (x : QuitRow I) (t : ℝ) (i : I) := quitRate x i / t ^ 2

lemma Sample.error (H : Sample Q C t x) (i : I) :
    |rivalRate Q x i / t ^ 2 * (passPay Q x i - stopPay Q x i) -
      linearGain Q (scaled x t) i| ≤ errorFactor Q C * t ^ 2 := by
  have ht := H.pos
  have he := payment_error i (lt_of_lt_of_le (by positivity) (H.rival i)) H.bound
  rw [div_mul_eq_mul_div, show linearGain Q (scaled x t) i =
    linearGain Q (quitRate x) i / t ^ 2 by
      simp only [linearGain, scaled, Finset.sum_div, div_mul_eq_mul_div],
    ← sub_div, abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity)]
  exact he.trans_eq (by ring)

lemma Sample.rest_eq (H : Sample Q C t x) (i : I) (hi : i ∉ hurt Q)
    (hs : errorFactor Q C * t < 1) : quitRate x i = t ^ 4 := by
  have ht := H.pos
  obtain ⟨ha, hb, _⟩ := H.rest i hi
  symm
  apply ha.eq_of_not_lt
  intro hg
  have h : 0 ≤ linearGain Q (scaled x t) i := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (div_nonneg (rate_mem x j).1 (sq_nonneg _))
      (le_of_not_gt fun hn => hi ⟨j, hn⟩)
  have hm := (one_le_div (by positivity : 0 < t ^ 2)).mpr (H.rival i)
  have hl := mul_le_mul_of_nonneg_left (show passPay Q x i - stopPay Q x i ≤ -t by
    linarith [hb hg]) (zero_le_one.trans hm)
  linarith only [h, hl, (abs_le.mp (H.error i)).1, mul_le_mul_of_nonneg_right hm ht.le,
    mul_lt_mul_of_pos_right hs ht]


lemma Sample.small_regret (H : Sample Q C t x) {ε : ℝ} (he : 0 < ε)
    (ht : t ≤ ε / 4) (hq : C * t ^ 2 < 1) (hs : errorFactor Q C * t < 1)
    (hb : 2 * Q.toStochasticGame.payoffBound * t ^ 2 ≤ ε / 4)
    (hg : ∀ i ∈ hurt Q, linearGain Q (scaled x t) i + errorFactor Q C * t ^ 2 ≤ ε / 4)
    (i : I) : stopPay Q x i ≤ received Q x i + ε / 4 ∧
      passPay Q x i ≤ received Q x i + ε / 4 := by
  have hp := H.pos
  have hm := H.rival i
  have hmp : 0 < rivalRate Q x i := lt_of_lt_of_le (by positivity) hm
  have hqm := hm.trans (rival_le_hazard Q x i)
  have hqp := hmp.trans_le (rival_le_hazard Q x i)
  have hl := rate_le_hazard Q x i
  have hlt := hl.trans_lt (H.bound.trans_lt hq)
  have hr := received_identity hmp
  constructor
  · have h : stopPay Q x i ≤ passPay Q x i + ε / 4 := by
      by_cases hi : i ∈ hurt Q
      · linarith [(H.core i hi).2 hlt]
      · exact ((H.rest i hi).2.2 hlt).trans (by gcongr)
    apply le_of_mul_le_mul_right _ hqp
    linarith only [hr, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl),
      mul_nonneg (rate_mem x i).1 he.le]
  by_cases hi : i ∈ hurt Q
  · have h : passPay Q x i - stopPay Q x i ≤ ε / 4 := by
      by_contra! hn
      have hw := (one_le_div (by positivity : 0 < t ^ 2)).mpr hm
      have hz := mul_le_mul_of_nonneg_right hw (lt_trans (by positivity) hn).le
      linarith only [hz, hn, (abs_le.mp (H.error i)).2, hg i hi]
    apply le_of_mul_le_mul_right _ hqp
    linarith only [hr, mul_le_mul_of_nonneg_left h (rate_mem x i).1,
      mul_le_mul_of_nonneg_right hl he.le]
  · apply pass_small hmp
    rw [H.rest_eq i hi hs]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg t),
      mul_le_mul_of_nonneg_left hqm he.le]

theorem samples [Nontrivial I] (h : BoundedFloors Q)
    (hn : ∀ i : I, ∃ j ∈ hurt Q, j ≠ i) :
    ∃ (C : ℝ) (τ : ℕ → ℝ) (x : ℕ → QuitRow I) (v : I → ℝ),
      Tendsto τ atTop (𝓝 0) ∧ (∀ n, Sample Q C (τ n) (x n)) ∧
      Tendsto (fun n => scaled (x n) (τ n)) atTop (𝓝 v) := by
  classical
  obtain ⟨C, τ, x, _, ht, H⟩ := h.sequence (hurt Q)
  have hs (n) : Sample Q C (τ n) (x n) := by
    obtain ⟨hp, hf, hq⟩ := H n
    refine ⟨hp, hq, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨j, hj, he⟩ := hn i
      exact le_trans (by simpa [hj] using hf.floorRate j) (rate_le_rival Q (x n) he)
    · exact ⟨by simpa [hi] using hf.floorRate i, fun he => by
        simpa [hi] using hf.interior i he⟩
    · exact ⟨by simpa [hi] using hf.floorRate i, by simpa [hi] using hf.active i,
        by simpa [hi] using hf.interior i⟩
  let s := fun n => scaled (x n) (τ n)
  have hc : IsCompact (Icc (fun _ : I => (0 : ℝ)) (fun _ => C)) := isCompact_Icc
  have hb (n) : s n ∈ Icc (fun _ : I => (0 : ℝ)) (fun _ => C) := by
    have hp := (hs n).pos
    exact ⟨fun i => div_nonneg (rate_mem _ _).1 (sq_nonneg _),
      fun i => (div_le_iff₀ (by positivity : 0 < τ n ^ 2)).mpr
        ((rate_le_hazard Q (x n) i).trans (hs n).bound)⟩
  obtain ⟨v, _, φ, hφ, hv⟩ := hc.tendsto_subseq hb
  exact ⟨C, τ ∘ φ, x ∘ φ, v, ht.comp hφ.tendsto_atTop, fun n => hs (φ n), hv⟩


end Uniform.Frontier.CardozoQuittingSPE2026
