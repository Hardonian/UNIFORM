/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Live

/-! # Uniform subgame bounds from local periodic comparisons -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

variable {I : Type} [Fintype I] [DecidableEq I] {Q : QuittingGame I}

open Filter

/-- A single Abel threshold works even for infinitely many histories. -/
theorem spe_of_averages {σ : Profile (@quittingAction I)}
    {v : History (@quittingAction I) → QuittingState I → I → ℝ} {ε : ℝ} {N : ℕ}
    (hε : 0 < ε) (hN : 1 ≤ N)
    (ha : ∀ n ≥ N, SubgameDelivers Q.toStochasticGame (fun x => average x n) v (ε / 2) σ) :
    IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ := by
  let G := Q.toStochasticGame
  let B := G.payoffBound + ε / 2
  have hb : G.payoffBound ≤ B := by unfold B; linarith
  have hs (ρ : Profile (@quittingAction I)) h s i t :
      |subgameStream G h s ρ i t| ≤ B := (G.abs_stage_le_payoffBound ρ i t h s).trans hb
  obtain ⟨hl, hl', hd⟩ := abel_avg_to_disc_l0 (G.payoffBound_nonneg.trans hb) (half_pos hε) hN
  refine ⟨v, N, _, hN, hl, hl', ?_, ?_⟩
  · intro n hn h s i
    obtain ⟨hv, hu⟩ := ha n hn h s i
    exact ⟨hv.trans (by linarith), fun τ ht => (hu τ ht).trans (by linarith)⟩
  intro l h0 h1 h s i
  have hc : ∀ _t : ℕ, |v h s i| ≤ B := by
    intro _
    have hv := abs_le.mp (ha N le_rfl h s i).1
    have hx := abs_le.mp (average_abs_le (fun t => G.abs_stage_le_payoffBound σ i t h s) hN)
    unfold B G at *
    unfold subgameStream at hv
    apply abs_le.mpr
    constructor <;> linarith
  have up := hd (hs σ h s i) (w := fun _ => v h s i) hc (fun n hn => by
    rw [average_const _ (hN.trans hn)]
    linarith [(abs_le.mp (ha n hn h s i).1).2]) l h0 h1
  have lo := hd (u := fun _ => v h s i) hc (hs σ h s i) (fun n hn => by
    rw [average_const _ (hN.trans hn)]
    linarith [(abs_le.mp (ha n hn h s i).1).1]) l h0 h1
  rw [discounted_const _ _ h0 (h1.trans_lt hl')] at up lo
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun ρ hρ => ?_⟩
  simpa only [show 2 * (ε / 2) = ε by ring] using
    hd (hs ρ h s i) (hs σ h s i) (fun n hn => (ha n hn h s i).2 ρ hρ) l h0 h1

/-- Charge one unit per live date until phase k, then restart with probability
at most 1-r. The bound is independent of the initial phase. -/
lemma periodic_budget {p k : ℕ} (hk : k < p) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    ∃ (C : ℕ → ℝ) (M : ℝ), (∀ t, 0 ≤ C t ∧ C t ≤ M) ∧
      ∀ t q, 0 ≤ q → (t % p = k → r ≤ q) → B + (1 - q) * C (t + 1) ≤ C t := by
  let d (t : ℕ) := if t % p ≤ k then k - t % p else p + k - t % p
  have hp : 0 < p := by omega
  have hd (t : ℕ) : d t < p := by
    have := Nat.mod_lt t hp
    unfold d
    split <;> omega
  have hs (t : ℕ) (ht : t % p ≠ k) : d (t + 1) + 1 = d t := by
    have := Nat.mod_lt t hp
    unfold d
    rw [← Nat.mod_add_mod]
    by_cases hm : t % p + 1 < p
    · rw [Nat.mod_eq_of_lt hm]
      split_ifs <;> omega
    · rw [show t % p + 1 = p by omega, Nat.mod_self]
      split_ifs <;> omega
  let L := p * B / r
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨fun t => L + d t * B, L + p * B, fun t => ⟨by positivity,
    by dsimp only; gcongr; exact (hd t).le⟩, ?_⟩
  intro t q hq ht
  dsimp only
  have hq' := mul_nonneg hq (show 0 ≤ (d (t + 1) : ℝ) * B by positivity)
  by_cases ht' : t % p = k
  · have hmul : (d (t + 1) : ℝ) + 1 ≤ p := by exact_mod_cast hd (t + 1)
    have he : r * L = p * B := mul_div_cancel₀ _ hr.ne'
    nlinarith [mul_le_mul_of_nonneg_right hmul hB, mul_le_mul_of_nonneg_right (ht ht') hL,
      show 0 ≤ (d t : ℝ) * B by positivity]
  · rw [← hs t ht', Nat.cast_add, Nat.cast_one]
    nlinarith

/-- The phase comparisons against pure actions extend to every behavioral update. -/
lemma update_comparison (Q : QuittingGame I) (σ : Profile (@quittingAction I)) (i : I)
    (h : History (@quittingAction I)) (τ : Strategy (@quittingAction I) i)
    {u w r : ℝ} (hu : ∀ b, advance Q (soloRow (liveRow σ h) i b) i w ≤ u)
    (hr : ∀ b, r ≤ hazard Q.toStochasticGame none (soloRow (liveRow σ h) i b)) :
    advance Q (liveRow (Function.update σ i τ) h) i w ≤ u ∧
    r ≤ hazard Q.toStochasticGame none (liveRow (Function.update σ i τ) h) := by
  let x := liveRow (Function.update σ i τ) h
  have hx := rate_mem x i
  have hm := sub_nonneg.mpr hx.2
  constructor
  · erw [split_advance Q _ i, liveRow_update, liveRow_update]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hu false) hm)
      (mul_le_mul_of_nonneg_left (hu true) hx.1)).trans (by linarith)
  · erw [hazard, split_row _ i, liveRow_update, liveRow_update]
    exact le_trans (by change r ≤ (1 - quitRate x i) * r + quitRate x i * r; linarith)
      (add_le_add (mul_le_mul_of_nonneg_left (hr false) hm)
        (mul_le_mul_of_nonneg_left (hr true) hx.1))

/-- The error budget does not grow with the number of completed periods. -/
theorem cumulative_bounds (Q : QuittingGame I) (σ : Profile (@quittingAction I)) (i : I)
    (v u C : ℕ → ℝ) (hC : ∀ t, 0 ≤ C t)
    (hcost : ∀ h : History (@quittingAction I), Q.toStochasticGame.payoffBound + |v h.length| +
      (1 - hazard Q.toStochasticGame none (liveRow σ h)) * C (h.length + 1) ≤ C h.length)
    (hu : ∀ h : History (@quittingAction I),
      advance Q (liveRow σ h) i (u (h.length + 1)) ≤ u h.length)
    (hle : ∀ t, v t ≤ u t)
    (n : ℕ) (h : History (@quittingAction I)) :
    ((∀ h : History (@quittingAction I),
      v h.length ≤ advance Q (liveRow σ h) i (v (h.length + 1))) →
      n * v h.length - C h.length ≤ cumStage Q.toStochasticGame σ i n h none) ∧
    cumStage Q.toStochasticGame σ i n h none ≤ n * u h.length + C h.length := by
  induction n generalizing h with
  | zero => simp [hC]
  | succ n ih =>
    obtain ⟨lo, up⟩ := ih (nextWait h)
    have len : (nextWait h).length = h.length + 1 := rfl
    rw [len] at up
    have hx := sub_nonneg.mpr (hazard_le_one Q.toStochasticGame none (liveRow σ h))
    have hm := abs_le.mp (abs_liveMean_le_payoffBound Q.toStochasticGame none (liveRow σ h) i)
    have hu' := mul_le_mul_of_nonneg_left (hu h) (Nat.cast_nonneg (α := ℝ) n)
    unfold advance at hu'
    rw [cum_live, Nat.cast_succ]
    constructor
    · intro hv
      specialize lo hv
      rw [len] at lo
      have hv' := mul_le_mul_of_nonneg_left (hv h) (Nat.cast_nonneg (α := ℝ) n)
      unfold advance at hv'
      linarith only [hv', mul_le_mul_of_nonneg_left lo hx, hm.1, hcost h, le_abs_self (v h.length)]
    · linarith only [hu', mul_le_mul_of_nonneg_left up hx, hm.2, hcost h,
        neg_le_abs (v h.length), hle h.length]

end Uniform.Frontier.CardozoQuittingSPE2026

