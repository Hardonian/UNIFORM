/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Uniform.MathEconLib991Phase3
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum.BigOperators

/-!
# Solan--Vieille (2003) four-player quitting example in the #991 adapter

This module instantiates the MathEconLib #991 UG1--UG4 adapter with the
four-player quitting-game canary of Eilon Solan and Nicolas Vieille,
*Quitting Games -- An Example*, International Journal of Game Theory 31 (2003),
365--381 (Fig. 2, printed page 370).

The raw payoff table takes values in `{-1, 0, 1, 4}` (maximum absolute value 4).
The `1/4`-rescaled table lies in `[-1, 1]`. For the rational period-2 profile
`(1/4, 0, 1/4, 0), (0, 1/4, 0, 1/4)`, the exact kernel-checked maximum unilateral
period-2 regret is `128/6475` (raw) and `32/6475` (rescaled).

## References

* E. Solan and N. Vieille (2003), *Quitting Games -- An Example*, International
  Journal of Game Theory 31, 365--381.
* E. Solan and N. Vieille (2001), *Quitting Games*, Mathematics of Operations
  Research 26(2), 265--285.
* E. Solan and N. Vieille (2002), *Correlated Equilibrium in Stochastic Games*,
  Games and Economic Behavior 38(2), 362--399.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991
namespace SolanVieille2002

/-- Four players indexed by `Fin 4`. -/
abbrev Player := Fin 4

/-- Phase-0 quitting probabilities `(1/4, 0, 1/4, 0)`. -/
def phase0 : Player → ℚ := ![1 / 4, 0, 1 / 4, 0]

/-- Phase-1 quitting probabilities `(0, 1/4, 0, 1/4)`. -/
def phase1 : Player → ℚ := ![0, 1 / 4, 0, 1 / 4]

/-- Raw payoff table indexed by the 4-bit quitting mask (bit `i` means player `i` quits).
Mask `0` is the all-continue continuation payoff `(0, 0, 0, 0)`. -/
def rawPayoffNat : Nat → Player → ℚ
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 4, 0, 0]
  | 2 => ![4, 1, 0, 0]
  | 3 => ![1, 1, 1, 1]
  | 4 => ![0, 0, 1, 4]
  | 5 => ![1, 1, 1, 0]
  | 6 => ![0, 1, 1, 1]
  | 7 => ![1, 0, 0, 0]
  | 8 => ![0, 0, 4, 1]
  | 9 => ![1, 0, 1, 1]
  | 10 => ![1, 1, 0, 1]
  | 11 => ![0, 1, 0, 0]
  | 12 => ![1, 1, 1, 1]
  | 13 => ![0, 0, 0, 1]
  | 14 => ![0, 0, 1, 0]
  | 15 => ![-1, -1, -1, -1]
  | _ => ![0, 0, 0, 0]

/-- Raw payoff vector for mask `m : Fin 16`. -/
def rawPayoff (m : Fin 16) : Player → ℚ := rawPayoffNat m.val

/-- `1/4`-rescaled payoff table lying in `[-1, 1]`. -/
def rescaledPayoff (m : Fin 16) : Player → ℚ := fun i => rawPayoff m i / 4

/-- Quitting mask of a joint binary action (true means quit). -/
def maskNat (a : Player → Bool) : Nat :=
  (if a 0 then 1 else 0) + (if a 1 then 2 else 0) +
    (if a 2 then 4 else 0) + (if a 3 then 8 else 0)

/-- The Solan--Vieille (2003) quitting game in exact rational payoffs. -/
def solanVieilleQuittingGame : QuittingGame Player where
  continuation := fun _ => 0
  payoff a i := rawPayoffNat (maskNat a) i

/-- The Solan--Vieille (2003) data instantiated as a #991 stochastic game, with
absorbing payoffs encoded as constant self-loops. -/
def solanVieille2002 : Game (@quittingAction Player) :=
  solanVieilleQuittingGame.toStochasticGame

/-- Weight of quitting mask `m` under independent quitting probabilities `q`. -/
def weight (q : Player → ℚ) (m : Fin 16) : ℚ :=
  ∏ i : Player, if ((m.val / 2 ^ i.val) % 2 = 1) then q i else 1 - q i

/-- Probability that all four players continue. -/
def survival (q : Player → ℚ) : ℚ := ∏ i : Player, (1 - q i)

/-- Expected absorbing stage reward for player `i` under quitting profile `q`. -/
def stageReward (payoff : Fin 16 → Player → ℚ) (q : Player → ℚ) (i : Player) : ℚ :=
  ∑ m : Fin 16, if m = 0 then 0 else weight q m * payoff m i

/-- Limiting payoff at the start of phase `0` of a period-2 profile. -/
def value0 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) : ℚ :=
  (stageReward payoff q0 i + survival q0 * stageReward payoff q1 i) /
    (1 - survival q0 * survival q1)

/-- Limiting payoff at the start of phase `1` of a period-2 profile. -/
def value1 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) : ℚ :=
  (stageReward payoff q1 i + survival q1 * stageReward payoff q0 i) /
    (1 - survival q0 * survival q1)

/-- Replace player `i`'s quitting probability in one phase by a pure action. -/
def setPlayer (q : Player → ℚ) (i : Player) (action : Bool) : Player → ℚ :=
  fun j => if j = i then (if action then 1 else 0) else q j

/-- Payoff of player `i` from phase `0` under pure period-2 policy `(a0, a1)`. -/
def policyValue0 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player)
    (a0 a1 : Bool) : ℚ :=
  value0 payoff (setPlayer q0 i a0) (setPlayer q1 i a1) i

/-- Payoff of player `i` from phase `1` under pure period-2 policy `(a0, a1)`. -/
def policyValue1 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player)
    (a0 a1 : Bool) : ℚ :=
  value1 payoff (setPlayer q0 i a0) (setPlayer q1 i a1) i

/-- Best pure period-2 deviation payoff from phase `0`, including the incumbent value. -/
def bestDeviationValue0 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) : ℚ :=
  max (value0 payoff q0 q1 i)
    (max (policyValue0 payoff q0 q1 i false false)
      (max (policyValue0 payoff q0 q1 i false true)
        (max (policyValue0 payoff q0 q1 i true false)
          (policyValue0 payoff q0 q1 i true true))))

/-- Best pure period-2 deviation payoff from phase `1`, including the incumbent value. -/
def bestDeviationValue1 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) : ℚ :=
  max (value1 payoff q0 q1 i)
    (max (policyValue1 payoff q0 q1 i false false)
      (max (policyValue1 payoff q0 q1 i false true)
        (max (policyValue1 payoff q0 q1 i true false)
          (policyValue1 payoff q0 q1 i true true))))

/-- Phase-0 unilateral period-2 regret for player `i`. -/
def regret0 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) : ℚ :=
  bestDeviationValue0 payoff q0 q1 i - value0 payoff q0 q1 i

/-- Phase-1 unilateral period-2 regret for player `i`. -/
def regret1 (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) : ℚ :=
  bestDeviationValue1 payoff q0 q1 i - value1 payoff q0 q1 i

/-- Maximum over the four players. -/
def maxPlayerRegret (r : Player → ℚ) : ℚ :=
  max (r 0) (max (r 1) (max (r 2) (r 3)))

/-- Maximum unilateral period-2 regret across both starting phases and all players. -/
def maxRegret (payoff : Fin 16 → Player → ℚ) : ℚ :=
  max (maxPlayerRegret fun i => regret0 payoff phase0 phase1 i)
    (maxPlayerRegret fun i => regret1 payoff phase0 phase1 i)

/-! ## Kernel-checked arithmetic -/

/-- Raw Solan--Vieille payoffs are bounded in absolute value by `4`. -/
theorem rawPayoff_abs_le_four (m : Fin 16) (i : Player) : |rawPayoff m i| ≤ 4 := by
  fin_cases m <;> fin_cases i <;> norm_num [rawPayoff, rawPayoffNat]

/-- The raw payoff table attains absolute value `4`. -/
theorem rawPayoff_attains_four : ∃ m i, |rawPayoff m i| = 4 := by
  refine ⟨2, 0, ?_⟩
  norm_num [rawPayoff, rawPayoffNat]

/-- The `1/4`-rescaled payoffs lie in `[-1, 1]`. -/
theorem rescaledPayoff_abs_le_one (m : Fin 16) (i : Player) : |rescaledPayoff m i| ≤ 1 := by
  fin_cases m <;> fin_cases i <;> norm_num [rescaledPayoff, rawPayoff, rawPayoffNat]

/-- Scaling all payoffs by a constant scales stage rewards linearly. -/
lemma stageReward_scale (c : ℚ) (payoff : Fin 16 → Player → ℚ) (q : Player → ℚ) (i : Player) :
    stageReward (fun m i => c * payoff m i) q i = c * stageReward payoff q i := by
  unfold stageReward
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · simp
  · ring

/-- Scaling all payoffs by a constant scales phase-0 values linearly. -/
lemma value0_scale (c : ℚ) (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) :
    value0 (fun m i => c * payoff m i) q0 q1 i = c * value0 payoff q0 q1 i := by
  unfold value0
  rw [stageReward_scale c payoff q0 i, stageReward_scale c payoff q1 i]
  ring

/-- Scaling all payoffs by a constant scales phase-1 values linearly. -/
lemma value1_scale (c : ℚ) (payoff : Fin 16 → Player → ℚ) (q0 q1 : Player → ℚ) (i : Player) :
    value1 (fun m i => c * payoff m i) q0 q1 i = c * value1 payoff q0 q1 i := by
  unfold value1
  rw [stageReward_scale c payoff q0 i, stageReward_scale c payoff q1 i]
  ring

/-- Positive scaling commutes with binary `max` on rationals. -/
lemma max_scale_of_pos {c : ℚ} (hc : 0 < c) (a b : ℚ) : max (c * a) (c * b) = c * max a b := by
  rcases le_total a b with h | h
  · have hle : c * a ≤ c * b := mul_le_mul_of_nonneg_left h (le_of_lt hc)
    rw [max_eq_right h, max_eq_right hle]
  · have hle : c * b ≤ c * a := mul_le_mul_of_nonneg_left h (le_of_lt hc)
    rw [max_eq_left h, max_eq_left hle]

/-- Scaling all payoffs by a positive constant scales best phase-0 deviation values. -/
lemma bestDeviationValue0_scale (c : ℚ) (hc : 0 < c) (payoff : Fin 16 → Player → ℚ)
    (q0 q1 : Player → ℚ) (i : Player) :
    bestDeviationValue0 (fun m i => c * payoff m i) q0 q1 i =
      c * bestDeviationValue0 payoff q0 q1 i := by
  unfold bestDeviationValue0 policyValue0
  simp only [value0_scale, max_scale_of_pos hc]

/-- Scaling all payoffs by a positive constant scales best phase-1 deviation values. -/
lemma bestDeviationValue1_scale (c : ℚ) (hc : 0 < c) (payoff : Fin 16 → Player → ℚ)
    (q0 q1 : Player → ℚ) (i : Player) :
    bestDeviationValue1 (fun m i => c * payoff m i) q0 q1 i =
      c * bestDeviationValue1 payoff q0 q1 i := by
  unfold bestDeviationValue1 policyValue1
  simp only [value1_scale, max_scale_of_pos hc]

/-- Scaling all payoffs by a positive constant scales phase-0 regrets linearly. -/
lemma regret0_scale (c : ℚ) (hc : 0 < c) (payoff : Fin 16 → Player → ℚ)
    (q0 q1 : Player → ℚ) (i : Player) :
    regret0 (fun m i => c * payoff m i) q0 q1 i = c * regret0 payoff q0 q1 i := by
  unfold regret0
  simp only [bestDeviationValue0_scale c hc, value0_scale]
  ring

/-- Scaling all payoffs by a positive constant scales phase-1 regrets linearly. -/
lemma regret1_scale (c : ℚ) (hc : 0 < c) (payoff : Fin 16 → Player → ℚ)
    (q0 q1 : Player → ℚ) (i : Player) :
    regret1 (fun m i => c * payoff m i) q0 q1 i = c * regret1 payoff q0 q1 i := by
  unfold regret1
  simp only [bestDeviationValue1_scale c hc, value1_scale]
  ring

/-- Positive scaling commutes with the four-player maximum. -/
lemma maxPlayerRegret_scale (c : ℚ) (hc : 0 < c) (r : Player → ℚ) :
    maxPlayerRegret (fun i => c * r i) = c * maxPlayerRegret r := by
  unfold maxPlayerRegret
  simp only [max_scale_of_pos hc]

/-- Positive scaling of all payoffs scales the maximum regret by the same factor. -/
lemma maxRegret_scale (c : ℚ) (hc : 0 < c) (payoff : Fin 16 → Player → ℚ) :
    maxRegret (fun m i => c * payoff m i) = c * maxRegret payoff := by
  unfold maxRegret
  simp only [regret0_scale c hc, regret1_scale c hc, maxPlayerRegret_scale c hc,
    max_scale_of_pos hc]

set_option maxHeartbeats 2000000 in
-- Concrete kernel arithmetic audit expands all 16-mask stage rewards and deviations.
/-- Maximum raw unilateral period-2 regret is exactly `128/6475`. -/
theorem solanVieille2002RegretMax :
    maxRegret rawPayoff = 128 / 6475 := by
  simp [maxRegret, maxPlayerRegret, regret0, regret1, bestDeviationValue0,
    bestDeviationValue1, policyValue0, policyValue1, value0, value1, stageReward, survival,
    weight, setPlayer, phase0, phase1, rawPayoff, rawPayoffNat, Fin.sum_univ_succ,
    Fin.prod_univ_four]
  norm_num

/-- Maximum `1/4`-rescaled unilateral period-2 regret is exactly `32/6475`. -/
theorem solanVieille2002RegretMaxRescaled :
    maxRegret rescaledPayoff = 32 / 6475 := by
  have hscale : rescaledPayoff = fun m i => (1 / 4 : ℚ) * rawPayoff m i := by
    funext m i
    simp only [rescaledPayoff]
    ring
  rw [hscale, maxRegret_scale (1 / 4) (by norm_num) rawPayoff,
    solanVieille2002RegretMax]
  norm_num

/-- General `1/4` positive-scaling equivariance recovers the rescaled regret cross-check. -/
theorem solanVieille2002RescaledRegretScale :
    maxRegret rescaledPayoff = (1 / 4 : ℚ) * maxRegret rawPayoff := by
  have hscale : rescaledPayoff = fun m i => (1 / 4 : ℚ) * rawPayoff m i := by
    funext m i
    simp only [rescaledPayoff]
    ring
  rw [hscale, maxRegret_scale (1 / 4) (by norm_num) rawPayoff]

/-- The `1/4`-scaled stochastic-game canary obtained from the general `Game.scale` API. -/
def solanVieille2002Scaled : Game (@quittingAction Player) :=
  solanVieille2002.scale (1 / 4 : ℝ)

/-- Stream scaling for the `1/4`-scaled Solan--Vieille stochastic-game canary. -/
theorem solanVieille2002Scaled_stream_scale (s : QuittingState Player)
    (σ : Profile (@quittingAction Player)) (i : Player) (t : ℕ) :
    solanVieille2002Scaled.stream s σ i t =
      (1 / 4 : ℝ) * solanVieille2002.stream s σ i t :=
  solanVieille2002.stream_scale (1 / 4) s σ i t

end SolanVieille2002
end Uniform.MathEconLib991
