/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991SolanVieille

/-!
# Solan--Vieille period-2 semantic bridge

Connects the rational four-player Solan--Vieille canary to the generic stochastic-game
stream semantics: period-2 phase profiles, zero/successor unfolding, two-step recurrence,
payoff bound, and `1/4`-scaling.
-/

@[expose] public noncomputable section

open Finset

namespace Uniform.MathEconLib991

/-- Bernoulli distribution on `Bool` with probability `p` of `true`. -/
def boolFinDist (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist Bool where
  pmf b := if b then p else 1 - p
  nonneg b := by
    cases b <;> simp
    · linarith
    · linarith
  sum_one := by
    simp

/-- Phase profile for a quitting game: active state uses the rational quitting probabilities,
absorbing states use the singleton stay action. -/
@[nolint unusedArguments]
def quittingPhaseProfile {I : Type} [Fintype I] [DecidableEq I]
    (q : I → ℚ) (hq : ∀ i, 0 ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ 1) :
    Profile (@quittingAction I) := by
  classical
  exact fun i h s =>
    match s with
    | none => boolFinDist (q i : ℝ) (hq i).1 (hq i).2
    | some _ => FinDist.pure ()

namespace SolanVieille2002

lemma phase0_bounds (i : Player) : 0 ≤ (phase0 i : ℝ) ∧ (phase0 i : ℝ) ≤ 1 := by
  fin_cases i <;> norm_num [phase0]

lemma phase1_bounds (i : Player) : 0 ≤ (phase1 i : ℝ) ∧ (phase1 i : ℝ) ≤ 1 := by
  fin_cases i <;> norm_num [phase1]

/-- Phase-0 behavioral profile for the Solan--Vieille quitting game. -/
def phase0Profile : Profile (@quittingAction Player) :=
  quittingPhaseProfile phase0 phase0_bounds

/-- Phase-1 behavioral profile for the Solan--Vieille quitting game. -/
def phase1Profile : Profile (@quittingAction Player) :=
  quittingPhaseProfile phase1 phase1_bounds

/-- Period-2 behavioral profile for the Solan--Vieille stochastic-game canary. -/
def periodTwoProfile : Profile (@quittingAction Player) :=
  Game.periodTwoProfile phase0Profile phase1Profile

/-- Zero-step stream payoff equals the phase-0 stage payoff. -/
theorem periodTwo_stream_zero (i : Player) :
    solanVieille2002.stream none periodTwoProfile i 0 =
      solanVieille2002.stage phase0Profile i 0 [] none := by
  unfold Game.stream
  exact Game.stage_zero_periodTwo solanVieille2002 phase0Profile phase1Profile i none

/-- One-step stream unfolding for the Solan--Vieille period-2 profile. -/
theorem periodTwo_stream_succ (i : Player) (t : ℕ) :
    solanVieille2002.stream none periodTwoProfile i (t + 1) =
      (jointLaw periodTwoProfile [] none).expect (fun a =>
        (solanVieille2002.transition none a).expect fun s' =>
          solanVieille2002.stage periodTwoProfile i t (⟨none, a⟩ :: []) s') := by
  unfold Game.stream
  exact Game.stage_succ_periodTwo solanVieille2002 phase0Profile phase1Profile i t [] none

/-- Continuation assembly instantiated at the Solan--Vieille initial active state. -/
theorem periodTwo_assembled_stage_succ (i : Player) (t : ℕ) :
    solanVieille2002.stage
        (Game.Continuation.assemble none (fun i => phase0Profile i [] none)
          (fun _ _ => periodTwoProfile) periodTwoProfile) i (t + 1) [] none =
      (FinDist.productD (fun i => phase0Profile i [] none)).expect (fun a =>
        (solanVieille2002.transition none a).expect (fun s' =>
          solanVieille2002.stage periodTwoProfile i t (⟨none, a⟩ :: []) s')) := by
  exact Game.Continuation.assemble_stage_succ solanVieille2002 none
    (fun i => phase0Profile i [] none) (fun _ _ => periodTwoProfile)
    periodTwoProfile i t

/-- Two-step period-2 recurrence for the Solan--Vieille stream payoff. -/
theorem periodTwo_stream_two_step (i : Player) (t : ℕ) :
    solanVieille2002.stream none periodTwoProfile i (t + 2) =
      (jointLaw periodTwoProfile [] none).expect (fun a =>
        (solanVieille2002.transition none a).expect fun s' =>
          (jointLaw periodTwoProfile (⟨none, a⟩ :: []) s').expect fun a' =>
            (solanVieille2002.transition s' a').expect fun s'' =>
              solanVieille2002.stage periodTwoProfile i t
                (⟨s', a'⟩ :: ⟨none, a⟩ :: []) s'') := by
  have h2 : t + 2 = (t + 1) + 1 := by omega
  unfold Game.stream
  rw [h2]
  change solanVieille2002.stage periodTwoProfile i ((t + 1) + 1) [] none =
    (jointLaw periodTwoProfile [] none).expect (fun a =>
      (solanVieille2002.transition none a).expect fun s' =>
        (jointLaw periodTwoProfile (⟨none, a⟩ :: []) s').expect fun a' =>
          (solanVieille2002.transition s' a').expect fun s'' =>
            solanVieille2002.stage periodTwoProfile i t
              (⟨s', a'⟩ :: ⟨none, a⟩ :: []) s'')
  rw [Game.stage_succ]
  apply FinDist.expect_congr (jointLaw periodTwoProfile [] none)
  intro a
  apply FinDist.expect_congr (solanVieille2002.transition none a)
  intro s'
  rw [Game.stage_succ]

/-- Stream payoff bound applies to the Solan--Vieille period-2 profile. -/
theorem periodTwo_abs_stream_le_payoffBound (i : Player) (t : ℕ) :
    |solanVieille2002.stream none periodTwoProfile i t| ≤
      solanVieille2002.payoffBound :=
  solanVieille2002.abs_stream_le_payoffBound none periodTwoProfile i t

/-- `1/4`-scaled Solan--Vieille stream payoff. -/
theorem periodTwo_scaled_stream (i : Player) (t : ℕ) :
    solanVieille2002Scaled.stream none periodTwoProfile i t =
      (1 / 4 : ℝ) * solanVieille2002.stream none periodTwoProfile i t :=
  solanVieille2002Scaled_stream_scale none periodTwoProfile i t

/-- The `1/4`-scaled Solan--Vieille stream is bounded by `1/4` of the raw payoff bound. -/
theorem periodTwo_scaled_abs_stream_le (i : Player) (t : ℕ) :
    |solanVieille2002Scaled.stream none periodTwoProfile i t| ≤
      (1 / 4 : ℝ) * solanVieille2002.payoffBound := by
  rw [periodTwo_scaled_stream]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact mul_le_mul_of_nonneg_left (periodTwo_abs_stream_le_payoffBound i t) (by norm_num)

end SolanVieille2002

end Uniform.MathEconLib991
