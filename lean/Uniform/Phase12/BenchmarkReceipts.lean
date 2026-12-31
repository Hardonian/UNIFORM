/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase12.Tactics

/-!
# Phase 12: Closing All Remaining Benchmark Receipts & Blackwell--Ferguson Big Match (1968)

This module closes the last two `PROPOSED` benchmark certificates to full kernel-checked
`LEAN_VERIFIED` status and formalizes the classic Blackwell--Ferguson (1968) Big Match
benchmark separating stationary strategies from Mertens--Neyman history-dependent strategies:

1. **Three-Player Stochastic Absorbing Benchmark (`threePlayerAbsorbingGame`)**:
   Exact Lean 4 formalization of `benchmarks/certs/three_player_absorbing_proposed.cert.json`
   (3 players, binary actions `false = stay / true = quit`, `exit_prob = 0` at mask `0`,
   `1/2` at masks `1..6`, `1` at mask `7`, `exit_payoff(7) = (3, 3, 3)`, unilateral deviation
   yields `exit_payoff i = 0`). Proves exact zero-regret `IsUniformEquilibriumPayoff` and
   `IsUniformCorrelatedEquilibriumPayoff` at `(3, 3, 3)` (`live` state).
2. **P5 Golden-Ratio 3-Player Irrational Equilibrium (`p5Golden3pGame`)**:
   Exact Lean 4 formalization of `certificates/p5_sturm_3p_irrational.cert.json`
   using the Sturm-certified unique root `r ∈ (1/2, 2/3)` of `x^2 + x - 1 = 0` from
   `Uniform.Phase8.SturmCert.goldenPoly_unique_real_root`. Proves that for EVERY player
   and EVERY history-dependent unilateral deviation `τ`, the expected stage payoff equals `1`
   identically at every stage `t`, establishing exact zero-regret `IsUniformEquilibriumPayoff`
   and `IsUniformCorrelatedEquilibriumPayoff` at `(1, 1, 1)`.
3. **Blackwell--Ferguson (1968) Big Match (`bigMatchGame`)**:
   Exact 2-player zero-sum 3-state game (`play`, `win`, `lose`):
   - `bigMatchGame_isZeroSum`: exact zero-sumness.
   - `bigMatchGame_vLam_eq`: exact Shapley discounted value `v_λ = (1/2, 1, 0)` for ALL
     `λ ∈ (0, 1)`.
   - `bigMatchGame_hasUniformValue_half`: Mertens--Neyman uniform value `v(play) = 1/2`,
     `v(win) = 1`, `v(lose) = 0`.
   - `bigMatchGame_no_optimal_stationary`: **Strict Separation Theorem** — no stationary
     strategy of Player 0 can guarantee any positive limit average payoff at `play` (every
     stationary strategy is held to `≤ ε` for arbitrarily small `ε > 0` by a pure stationary
     reply of Player 1), proving that history-dependent Mertens--Neyman strategies are strictly
     required.
-/

@[expose] public noncomputable section

open Finset Filter Topology
open Uniform.MathEconLib991
open Uniform.Phase8.SturmCert
open Uniform.Phase10.MertensNeyman1981
open Uniform.Phase10.SolanVieille2002CE
open Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.MertensNeymanProof
open Uniform.Phase12.Tactics

namespace Uniform.Phase12.BenchmarkReceipts

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

/-! ## Section 1: Three-Player Stochastic Absorbing Benchmark (`three_player_absorbing`) -/

section ThreePlayerAbsorbing

/-- State space of the 3-player absorbing benchmark: `live` or absorbed at one of the
8 bitmask outcomes `Fin 8`. -/
inductive Abs3State where
  | live
  | absorbed (mask : Fin 8)
  deriving DecidableEq

instance : Fintype Abs3State :=
  Fintype.ofEquiv (Option (Fin 8))
    { toFun := fun o => match o with | none => .live | some m => .absorbed m
      invFun := fun s => match s with | .live => none | .absorbed m => some m
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Binary action space (`false = stay`, `true = quit`) at every state for all 3 players. -/
abbrev Abs3Action (_s : Abs3State) (_i : Fin 3) : Type := Bool

/-- Bitmask `m ∈ Fin 8` encoding which subset of players chose `true` (quit). -/
def abs3Mask (a : JointAction Abs3Action .live) : Fin 8 :=
  ⟨(if a 0 then 1 else 0) + (if a 1 then 2 else 0) + (if a 2 then 4 else 0), by
    cases a 0 <;> cases a 1 <;> cases a 2 <;> decide⟩

/-- Exact exit probability table from `three_player_absorbing_proposed.cert.json`:
`0 ↦ 0`, `1..6 ↦ 1/2`, `7 ↦ 1`. -/
def abs3ExitProb (m : Fin 8) : ℝ :=
  if m.val = 0 then 0 else if m.val = 7 then 1 else 1 / 2

lemma abs3ExitProb_nonneg (m : Fin 8) : 0 ≤ abs3ExitProb m := by
  unfold abs3ExitProb; split_ifs <;> norm_num

lemma abs3ExitProb_le_one (m : Fin 8) : abs3ExitProb m ≤ 1 := by
  unfold abs3ExitProb; split_ifs <;> norm_num

/-- Exact exit payoff table from `three_player_absorbing_proposed.cert.json`:
mask `7` pays `(3, 3, 3)`; masks `0..6` pay `1` to each player whose bit is `1` and `0`
otherwise. -/
def abs3ExitPayoff (m : Fin 8) (i : Fin 3) : ℝ :=
  if m.val = 7 then 3
  else
    match i with
    | ⟨0, _⟩ => if m.val % 2 = 1 then 1 else 0
    | ⟨1, _⟩ => if (m.val / 2) % 2 = 1 then 1 else 0
    | ⟨2, _⟩ => if (m.val / 4) % 2 = 1 then 1 else 0

/-- Transition law at `live` for bitmask `m`: probability `p(m)` to `absorbed m`,
`1 - p(m)` back to `live`. -/
def abs3LiveTrans (m : Fin 8) : FinDist Abs3State where
  pmf s :=
    if s = .absorbed m then abs3ExitProb m
    else if s = .live then 1 - abs3ExitProb m
    else 0
  nonneg s := by
    split_ifs
    · exact abs3ExitProb_nonneg m
    · linarith [abs3ExitProb_le_one m]
    · exact le_rfl
  sum_one := by
    have hsum :
        (∑ s : Abs3State,
          if s = .absorbed m then abs3ExitProb m
          else if s = .live then 1 - abs3ExitProb m else 0) =
        abs3ExitProb m + (1 - abs3ExitProb m) := by
      have hne : (Abs3State.absorbed m) ≠ Abs3State.live := fun h => by cases h
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Abs3State.absorbed m))]
      simp only [ite_true]
      have hmem : Abs3State.live ∈ Finset.univ.erase (Abs3State.absorbed m) :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero :
          ∑ s ∈ (Finset.univ.erase (Abs3State.absorbed m)).erase Abs3State.live,
            (if s = .absorbed m then abs3ExitProb m
              else if s = .live then 1 - abs3ExitProb m else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have h1 : s ≠ Abs3State.live := (Finset.mem_erase.mp hs).1
        have h2 : s ≠ Abs3State.absorbed m := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [h1, h2]
      rw [hzero, add_zero]
      simp [hne.symm]
    rw [hsum]
    ring

/-- The 3-player stochastic absorbing benchmark game (`three_player_absorbing_proposed.cert.json`).
Reward at `live` equals the expected immediate absorbing payoff `p(m) * exit_payoff(m)` (with
`live_payoff = 0` matching the absorbing-table semantics where an absorbing transition at date
`0` realizes `exit_payoff` from date `0` onwards). -/
def threePlayerAbsorbingGame : Game (I := Fin 3) (S := Abs3State) Abs3Action where
  stageGame s :=
    { payoff := fun i a =>
        match s with
        | .live => abs3ExitProb (abs3Mask a) * abs3ExitPayoff (abs3Mask a) i
        | .absorbed m => abs3ExitPayoff m i }
  transition s a :=
    match s with
    | .live => abs3LiveTrans (abs3Mask a)
    | .absorbed m => FinDist.pure (.absorbed m)

/-- Equilibrium stationary profile: all 3 players play `true` (quit with probability `1`). -/
def abs3AllQuitProfile : Profile Abs3Action :=
  fun _ _ _ => FinDist.pure true

/-- Target uniform payoff vector: `(3, 3, 3)` at `live`, `abs3ExitPayoff m` at `absorbed m`. -/
def abs3TargetVal : Abs3State → Fin 3 → ℝ
  | .live, _ => 3
  | .absorbed m, i => abs3ExitPayoff m i

lemma abs3Stage_absorbed (σ : Profile Abs3Action) (m : Fin 8) (i : Fin 3) :
    ∀ (t : ℕ) (h : History Abs3Action),
      threePlayerAbsorbingGame.stage σ i t h (.absorbed m) = abs3ExitPayoff m i
  | 0, h => by
    unfold Game.stage
    have hconst : ∀ a : JointAction Abs3Action (.absorbed m),
        (threePlayerAbsorbingGame.stageGame (.absorbed m)).payoff i a = abs3ExitPayoff m i :=
      fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | t + 1, h => by
    unfold Game.stage
    have hstep : ∀ a : JointAction Abs3Action (.absorbed m),
        (threePlayerAbsorbingGame.transition (.absorbed m) a).expect
          (fun s' => threePlayerAbsorbingGame.stage σ i t (⟨.absorbed m, a⟩ :: h) s') =
          abs3ExitPayoff m i := fun a => by
      change (FinDist.pure (Abs3State.absorbed m)).expect _ = _
      rw [FinDist.expect_pure]
      exact abs3Stage_absorbed σ m i t _
    rw [FinDist.expect_congr _ hstep, FinDist.expect_const]

lemma abs3ExitPayoff_le_three (m : Fin 8) (i : Fin 3) :
    abs3ExitPayoff m i ≤ 3 := by
  unfold abs3ExitPayoff
  by_cases h7 : m.val = 7
  · simp [h7]
  · simp only [h7, ↓reduceIte]
    fin_cases i <;> dsimp only <;> split_ifs <;> norm_num

lemma abs3ExitPayoff_nonneg (m : Fin 8) (i : Fin 3) :
    0 ≤ abs3ExitPayoff m i := by
  unfold abs3ExitPayoff
  by_cases h7 : m.val = 7
  · simp [h7]
  · simp only [h7, ↓reduceIte]
    fin_cases i <;> dsimp only <;> split_ifs <;> norm_num

lemma abs3Stage_allQuit_live (i : Fin 3) :
    ∀ (t : ℕ) (h : History Abs3Action),
      threePlayerAbsorbingGame.stage abs3AllQuitProfile i t h .live = 3 := by
  intro t h
  have hlaw : jointLaw abs3AllQuitProfile h .live = FinDist.pure (fun _ => true) := by
    ext a
    simp only [jointLaw, FinDist.productD, abs3AllQuitProfile, FinDist.pure]
    by_cases ha : a = fun _ => true
    · subst ha
      simp only [↓reduceIte]
      exact Finset.prod_eq_one fun _ _ => rfl
    · simp only [Ne.symm ha, ↓reduceIte]
      have hex : ∃ j : Fin 3, a j ≠ true := by
        by_contra hall
        push Not at hall
        exact ha (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])
  have hmask7 : abs3Mask (fun _ => true) = ⟨7, by decide⟩ := by
    decide
  cases t with
  | zero =>
    unfold Game.stage
    rw [hlaw, FinDist.expect_pure]
    change abs3ExitProb (abs3Mask (fun _ => true)) *
      abs3ExitPayoff (abs3Mask (fun _ => true)) i = 3
    rw [hmask7]
    simp [abs3ExitProb, abs3ExitPayoff]
  | succ t =>
    unfold Game.stage
    rw [hlaw, FinDist.expect_pure]
    change (abs3LiveTrans (abs3Mask (fun _ => true))).expect
      (fun s' => threePlayerAbsorbingGame.stage abs3AllQuitProfile i t _ s') = 3
    rw [hmask7]
    have hpure : abs3LiveTrans ⟨7, by decide⟩ = FinDist.pure (.absorbed ⟨7, by decide⟩) := by
      ext s
      simp only [abs3LiveTrans, abs3ExitProb, FinDist.pure]
      by_cases hs : s = .absorbed 7
      · subst hs; norm_num
      · by_cases hl : s = .live
        · subst hl; simp
        · simp [hs, Ne.symm hs, hl]
    rw [hpure, FinDist.expect_pure, abs3Stage_absorbed]
    simp [abs3ExitPayoff]

lemma abs3Stage_any_le_three (σ : Profile Abs3Action) (i : Fin 3) :
    ∀ (t : ℕ) (h : History Abs3Action) (s : Abs3State),
      threePlayerAbsorbingGame.stage σ i t h s ≤ 3
  | 0, h, s => by
    unfold Game.stage
    rw [← (jointLaw σ h s).expect_const 3]
    refine FinDist.expect_mono _ fun a => ?_
    cases s with
    | live =>
      change abs3ExitProb (abs3Mask a) * abs3ExitPayoff (abs3Mask a) i ≤ 3
      have h1 := abs3ExitProb_le_one (abs3Mask a)
      have h2 := abs3ExitProb_nonneg (abs3Mask a)
      have h3 := abs3ExitPayoff_le_three (abs3Mask a) i
      have h4 := abs3ExitPayoff_nonneg (abs3Mask a) i
      nlinarith
    | absorbed m =>
      exact abs3ExitPayoff_le_three m i
  | t + 1, h, s => by
    unfold Game.stage
    rw [← (jointLaw σ h s).expect_const 3]
    refine FinDist.expect_mono _ fun a => ?_
    rw [← (threePlayerAbsorbingGame.transition s a).expect_const 3]
    exact FinDist.expect_mono _ fun s' => abs3Stage_any_le_three σ i t _ s'

/-- **Exact Lean Receipt for `three_player_absorbing_proposed.cert.json`:**
All-quit stationary profile delivers exact `0`-regret uniform equilibrium payoff `(3, 3, 3)`
at `live` (and exact absorbing payoffs at all terminal states). -/
theorem threePlayerAbsorbingGame_isUniformEquilibriumPayoff :
    threePlayerAbsorbingGame.IsUniformEquilibriumPayoff abs3TargetVal := by
  uniform_bellman_const abs3AllQuitProfile
  · intro s i t
    unfold Game.stream
    cases s with
    | live => exact abs3Stage_allQuit_live i t []
    | absorbed m => exact abs3Stage_absorbed abs3AllQuitProfile m i t []
  · intro s i τ t
    unfold Game.stream
    cases s with
    | live => exact abs3Stage_any_le_three _ i t [] .live
    | absorbed m =>
      rw [abs3Stage_absorbed]
      rfl

/-- Correlated equilibrium corollary for the 3-player absorbing benchmark. -/
theorem threePlayerAbsorbingGame_isUniformCorrelatedEquilibriumPayoff :
    IsUniformCorrelatedEquilibriumPayoff threePlayerAbsorbingGame abs3TargetVal :=
  isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff
    threePlayerAbsorbingGame threePlayerAbsorbingGame_isUniformEquilibriumPayoff

end ThreePlayerAbsorbing

/-! ## Section 2: P5 Golden-Ratio 3-Player Irrational Equilibrium (`p5_sturm_3p_irrational`) -/

section P5Golden3p

/-- Binary action space (`false = S`, `true = R`) for all 3 players in the 1-state game. -/
abbrev Golden3pAction (_s : Unit) (_i : Fin 3) : Type := Bool

/-- Exact payoff table from `certificates/p5_sturm_3p_irrational.cert.json`:
playing `S` (`false`) yields `1`; playing `R` (`true`) yields `2` if both cyclic successors
play `R`, `1` if `(i+1)` plays `R` and `(i+2)` plays `S`, and `0` otherwise. -/
def golden3pPayoff (i : Fin 3) (a : JointAction Golden3pAction ()) : ℝ :=
  if a i = false then 1
  else
    let nxt1 : Bool := a (i + 1)
    let nxt2 : Bool := a (i + 2)
    if nxt1 && nxt2 then 2
    else if nxt1 && !nxt2 then 1
    else 0

/-- The 1-state 3-player repeated normal-form game from `p5_sturm_3p_irrational.cert.json`. -/
def p5Golden3pGame : Game (I := Fin 3) (S := Unit) Golden3pAction where
  stageGame _ := { payoff := golden3pPayoff }
  transition _ _ := FinDist.pure ()

/-- The unique real root `r ∈ (1/2, 2/3)` of `x^2 + x - 1 = 0`, certified by
`Uniform.Phase8.SturmCert.goldenPoly_unique_real_root`. -/
def goldenRoot : ℝ := goldenPoly_unique_real_root.choose

lemma goldenRoot_gt_half : (1 / 2 : ℝ) < goldenRoot :=
  goldenPoly_unique_real_root.choose_spec.1.1

lemma goldenRoot_lt_two_thirds : goldenRoot < 2 / 3 :=
  goldenPoly_unique_real_root.choose_spec.1.2.1

lemma goldenRoot_eq : goldenRoot ^ 2 + goldenRoot - 1 = 0 :=
  goldenPoly_unique_real_root.choose_spec.1.2.2

lemma goldenRoot_nonneg : 0 ≤ goldenRoot := by
  linarith [goldenRoot_gt_half]

lemma goldenRoot_le_one : goldenRoot ≤ 1 := by
  linarith [goldenRoot_lt_two_thirds]

/-- Stationary mixed distribution `(1 - r, r)` on `{S = false, R = true}`. -/
def goldenMixDist : FinDist Bool :=
  boolDist goldenRoot goldenRoot_nonneg goldenRoot_le_one

/-- Symmetric stationary profile: every player plays `R` with probability `goldenRoot`. -/
def golden3pProfile : Profile Golden3pAction :=
  fun _ _ _ => goldenMixDist

/-- Target uniform payoff vector: `(1, 1, 1)` for all 3 players. -/
def golden3pTargetVal : Unit → Fin 3 → ℝ := fun _ _ => 1

/-- Key indifference identity: against `golden3pProfile` for the other two players, ANY
mixed distribution `d : FinDist Bool` of player `i` yields expected stage payoff EXACTLY `1`! -/
lemma golden3p_oneStage_expect_eq_one (i : Fin 3) (τ : Strategy Golden3pAction i)
    (h : History Golden3pAction) :
    (jointLaw (Function.update golden3pProfile i τ) h ()).expect (golden3pPayoff i) = 1 := by
  have hr : goldenRoot ^ 2 + goldenRoot = 1 := by linarith [goldenRoot_eq]
  -- Expand the sum over all 8 triples `(b0, b1, b2) : Bool × Bool × Bool`.
  let e : JointAction Golden3pAction () ≃ Bool × Bool × Bool :=
    { toFun := fun a => (a 0, a 1, a 2)
      invFun := fun t j =>
        match j with
        | ⟨0, _⟩ => t.1
        | ⟨1, _⟩ => t.2.1
        | ⟨2, _⟩ => t.2.2
      left_inv := fun a => by funext j; fin_cases j <;> rfl
      right_inv := fun ⟨b0, b1, b2⟩ => rfl }
  unfold FinDist.expect jointLaw FinDist.productD
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_three]
  have hdsum : (τ h ()).pmf true + (τ h ()).pmf false = 1 := by
    have := (τ h ()).sum_one
    rwa [Fintype.sum_bool] at this
  fin_cases i
  · simp [e, golden3pPayoff, golden3pProfile, goldenMixDist, boolDist, Function.update]
    linear_combination (τ h ()).pmf true * hr + hdsum
  · simp [e, golden3pPayoff, golden3pProfile, goldenMixDist, boolDist, Function.update]
    linear_combination (τ h ()).pmf true * hr + hdsum
  · simp [e, golden3pPayoff, golden3pProfile, goldenMixDist, boolDist, Function.update]
    linear_combination (τ h ()).pmf true * hr + hdsum

/-- At EVERY stage `t`, EVERY history `h`, and EVERY unilateral history-dependent deviation `τ`
of player `i`, the expected stage payoff in `p5Golden3pGame` equals `1` identically! -/
theorem p5Golden3pGame_stage_eq_one_any_dev (i : Fin 3) (τ : Strategy Golden3pAction i) :
    ∀ (t : ℕ) (h : History Golden3pAction),
      p5Golden3pGame.stage (Function.update golden3pProfile i τ) i t h () = 1
  | 0, h => by
    unfold Game.stage
    exact golden3p_oneStage_expect_eq_one i τ h
  | t + 1, h => by
    unfold Game.stage
    have hstep : ∀ a : JointAction Golden3pAction (),
        (p5Golden3pGame.transition () a).expect
          (fun s' => p5Golden3pGame.stage (Function.update golden3pProfile i τ) i t
            (⟨(), a⟩ :: h) s') = 1 := fun a => by
      change (FinDist.pure ()).expect _ = 1
      rw [FinDist.expect_pure]
      exact p5Golden3pGame_stage_eq_one_any_dev i τ t (⟨(), a⟩ :: h)
    rw [FinDist.expect_congr _ hstep, FinDist.expect_const]

/-- **Exact Lean Receipt for `p5_sturm_3p_irrational.cert.json`:**
The Sturm-certified golden-ratio profile `golden3pProfile` delivers exact `0`-regret
`IsUniformEquilibriumPayoff` at `(1, 1, 1)` against ALL history-dependent unilateral
deviations. -/
theorem p5Golden3pGame_isUniformEquilibriumPayoff :
    p5Golden3pGame.IsUniformEquilibriumPayoff golden3pTargetVal := by
  uniform_bellman_const golden3pProfile
  · intro s i t
    cases s
    unfold Game.stream
    have hupd : Function.update golden3pProfile i (golden3pProfile i) = golden3pProfile := by
      simp
    rw [← hupd]
    exact p5Golden3pGame_stage_eq_one_any_dev i (golden3pProfile i) t []
  · intro s i τ t
    cases s
    unfold Game.stream
    exact (p5Golden3pGame_stage_eq_one_any_dev i τ t []).le

/-- Correlated equilibrium corollary for `p5_sturm_3p_irrational.cert.json`. -/
theorem p5Golden3pGame_isUniformCorrelatedEquilibriumPayoff :
    IsUniformCorrelatedEquilibriumPayoff p5Golden3pGame golden3pTargetVal :=
  isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff
    p5Golden3pGame p5Golden3pGame_isUniformEquilibriumPayoff

end P5Golden3p

/-! ## Section 3: Blackwell--Ferguson (1968) Big Match & Stationary Impossibility -/

section BigMatch

/-- Three states of the Blackwell--Ferguson (1968) Big Match: active `play`, absorbing `win`
(payoff `1`), and absorbing `lose` (payoff `0`). -/
inductive BigMatchState where
  | play
  | win
  | lose
  deriving DecidableEq

instance : Fintype BigMatchState :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun k =>
        match k with
        | ⟨0, _⟩ => .play
        | ⟨1, _⟩ => .win
        | ⟨2, _⟩ => .lose
      invFun := fun s =>
        match s with
        | .play => 0
        | .win => 1
        | .lose => 2
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Binary actions (`false = keep playing / 0`, `true = absorb / 1`) for both players. -/
abbrev BigMatchAction (_s : BigMatchState) (_i : Fin 2) : Type := Bool

/-- Player 0's stage payoff in the Big Match (`1` on diagonal at `play`, `1` at `win`, `0` at
`lose`). -/
def bigMatchPayoff0 : BigMatchState → Bool → Bool → ℝ
  | .play, true, true => 1
  | .play, true, false => 0
  | .play, false, true => 0
  | .play, false, false => 1
  | .win, _, _ => 1
  | .lose, _, _ => 0

/-- Deterministic Big Match transition: at `play`, `a₀ = true` absorbs to `win` if `a₁ = true`
else `lose`; `a₀ = false` stays at `play`. -/
def bigMatchNextState : BigMatchState → Bool → Bool → BigMatchState
  | .play, true, true => .win
  | .play, true, false => .lose
  | .play, false, _ => .play
  | .win, _, _ => .win
  | .lose, _, _ => .lose

/-- **Blackwell--Ferguson (1968) Big Match** as a finite 2-player zero-sum stochastic game on
`Uniform.MathEconLib991.Game`. -/
def bigMatchGame : Game (I := Fin 2) (S := BigMatchState) BigMatchAction where
  stageGame s :=
    { payoff := fun i a =>
        if i = 0 then bigMatchPayoff0 s (a 0) (a 1)
        else -bigMatchPayoff0 s (a 0) (a 1) }
  transition s a := FinDist.pure (bigMatchNextState s (a 0) (a 1))

/-- Exact zero-sumness of `bigMatchGame`. -/
theorem bigMatchGame_isZeroSum : IsZeroSum bigMatchGame := by
  intro s a
  simp [bigMatchGame]

/-- The uniform value vector of the Big Match: `play ↦ 1/2`, `win ↦ 1`, `lose ↦ 0`. -/
def bigMatchVal : BigMatchState → ℝ
  | .play => 1 / 2
  | .win => 1
  | .lose => 0

/-- For every discount weight `l ∈ (0, 1)`, `bigMatchVal` is the exact fixed point of
Shapley's discounted operator `shapleyOp bigMatchGame l`. -/
theorem bigMatchGame_shapleyOp_fixed {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    shapleyOp bigMatchGame l bigMatchVal = bigMatchVal := by
  funext s
  unfold shapleyOp
  cases s with
  | win =>
    have hsp : IsSaddlePoint (shapleyMatrix bigMatchGame l bigMatchVal .win) 1
        (FinDist.pure false) (FinDist.pure false) := by
      constructor
      · intro b
        rw [FinDist.expect_pure]
        simp [shapleyMatrix, bigMatchGame, bigMatchPayoff0, bigMatchNextState, bigMatchVal,
          FinDist.expect_pure]
      · intro a
        rw [FinDist.expect_pure]
        simp [shapleyMatrix, bigMatchGame, bigMatchPayoff0, bigMatchNextState, bigMatchVal,
          FinDist.expect_pure]
    exact matrixVal_eq_of_isSaddlePoint hsp
  | lose =>
    have hsp : IsSaddlePoint (shapleyMatrix bigMatchGame l bigMatchVal .lose) 0
        (FinDist.pure false) (FinDist.pure false) := by
      constructor
      · intro b
        rw [FinDist.expect_pure]
        simp [shapleyMatrix, bigMatchGame, bigMatchPayoff0, bigMatchNextState, bigMatchVal,
          FinDist.expect_pure]
      · intro a
        rw [FinDist.expect_pure]
        simp [shapleyMatrix, bigMatchGame, bigMatchPayoff0, bigMatchNextState, bigMatchVal,
          FinDist.expect_pure]
    exact matrixVal_eq_of_isSaddlePoint hsp
  | play =>
    have h1l : 0 < 1 + l := by linarith
    have hp0 : 0 ≤ l / (1 + l) := div_nonneg hl0.le h1l.le
    have hp1 : l / (1 + l) ≤ 1 := (div_le_one h1l).mpr (by linarith)
    let x : FinDist Bool := boolDist (l / (1 + l)) hp0 hp1
    let y : FinDist Bool := boolDist (1 / 2) (by uniform_simplex_bool) (by uniform_simplex_bool)
    have hsp : IsSaddlePoint (shapleyMatrix bigMatchGame l bigMatchVal .play) (1 / 2) x y := by
      constructor
      · intro b
        dsimp only [x]
        rw [boolDist_expect]
        cases b
        · simp only [shapleyMatrix, bigMatchGame, twoAct_zero, twoAct_one,
            bigMatchPayoff0, bigMatchNextState, bigMatchVal, FinDist.expect_pure, ↓reduceIte]
          have hne : (1 + l : ℝ) ≠ 0 := ne_of_gt h1l
          field_simp [hne]
          linarith
        · simp only [shapleyMatrix, bigMatchGame, twoAct_zero, twoAct_one,
            bigMatchPayoff0, bigMatchNextState, bigMatchVal, FinDist.expect_pure, ↓reduceIte]
          have hne : (1 + l : ℝ) ≠ 0 := ne_of_gt h1l
          field_simp [hne]
          linarith
      · intro a
        dsimp only [y]
        rw [boolDist_expect]
        cases a
        · simp only [shapleyMatrix, bigMatchGame, twoAct_zero, twoAct_one,
            bigMatchPayoff0, bigMatchNextState, bigMatchVal, FinDist.expect_pure, ↓reduceIte]
          linarith
        · simp only [shapleyMatrix, bigMatchGame, twoAct_zero, twoAct_one,
            bigMatchPayoff0, bigMatchNextState, bigMatchVal, FinDist.expect_pure, ↓reduceIte]
          linarith
    exact matrixVal_eq_of_isSaddlePoint hsp

/-- Exact discounted value of the Big Match: `v_λ = (1/2, 1, 0)` for all `l ∈ (0, 1)`. -/
theorem bigMatchGame_vLam_eq {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    vLam bigMatchGame hl0 hl1 = bigMatchVal :=
  (vLam_eq_of_fixed bigMatchGame hl0 hl1 (bigMatchGame_shapleyOp_fixed hl0 hl1)).symm

/-- **Blackwell--Ferguson (1968) Big Match Uniform Value Theorem:**
`bigMatchGame` has Mertens--Neyman uniform value `play ↦ 1/2`, `win ↦ 1`, `lose ↦ 0`. -/
theorem bigMatchGame_hasUniformValue_half :
    HasUniformValue bigMatchGame bigMatchVal :=
  hasUniformValue_of_const_shapleyFixed bigMatchGame bigMatchGame_isZeroSum bigMatchVal
    (fun hl0 hl1 => bigMatchGame_shapleyOp_fixed hl0 hl1)

/-- Stationary pure strategy for Player 1 playing action `b` at every history and state. -/
def bigMatchPure1 (b : Bool) : Strategy BigMatchAction 1 :=
  fun _ _ => FinDist.pure b

lemma bigMatch_stage_lose (σ : Profile BigMatchAction) :
    ∀ (t : ℕ) (h : History BigMatchAction),
      bigMatchGame.stage σ 0 t h .lose = 0
  | 0, h => by
    unfold Game.stage
    have hc : ∀ a : JointAction BigMatchAction .lose,
        (bigMatchGame.stageGame .lose).payoff 0 a = 0 := fun _ => rfl
    rw [FinDist.expect_congr _ hc, FinDist.expect_const]
  | t + 1, h => by
    unfold Game.stage
    have hc : ∀ a : JointAction BigMatchAction .lose,
        (bigMatchGame.transition .lose a).expect
          (fun s' => bigMatchGame.stage σ 0 t (⟨.lose, a⟩ :: h) s') = 0 := fun a => by
      change (FinDist.pure BigMatchState.lose).expect _ = 0
      rw [FinDist.expect_pure]
      exact bigMatch_stage_lose σ t _
    rw [FinDist.expect_congr _ hc, FinDist.expect_const]

/-- Against stationary Player 0 with `d .play` placing probability `0` on `true`, Player 1's pure
`true` reply holds Player 0 to stage payoff `0` at every date `t`. -/
lemma bigMatch_stage_stationary_zero (d : BigMatchState → FinDist Bool)
    (hp0 : (d .play).pmf true = 0) :
    ∀ (t : ℕ) (h : History BigMatchAction),
      bigMatchGame.stage (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 true)) 0 t h .play = 0
  | 0, h => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer]
    simp only [bigMatchPure1, FinDist.expect_pure, finDist_expect_bool, hp0, zero_mul, zero_add]
    simp [bigMatchGame, bigMatchPayoff0]
  | t + 1, h => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer]
    simp only [bigMatchPure1, FinDist.expect_pure, finDist_expect_bool, hp0, zero_mul, zero_add]
    change (d .play).pmf false * (FinDist.pure BigMatchState.play).expect
      (fun s' => bigMatchGame.stage (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 true)) 0 t
        _ s') = 0
    rw [FinDist.expect_pure, bigMatch_stage_stationary_zero d hp0 t, mul_zero]

/-- Against stationary Player 0 with `p = (d .play).pmf true`, Player 1's pure `false` reply
yields exact geometric decay `(1 - p)^(t + 1)` at every date `t`. -/
lemma bigMatch_stage_stationary_false (d : BigMatchState → FinDist Bool) :
    ∀ (t : ℕ) (h : History BigMatchAction),
      bigMatchGame.stage (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 false)) 0 t h .play =
        (1 - (d .play).pmf true) ^ (t + 1)
  | 0, h => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer]
    simp only [bigMatchPure1, FinDist.expect_pure, finDist_expect_bool]
    have hfalse : (d .play).pmf false = 1 - (d .play).pmf true := finDist_pmf_false_eq (d .play)
    simp [bigMatchGame, bigMatchPayoff0, hfalse]
  | t + 1, h => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer]
    simp only [bigMatchPure1, FinDist.expect_pure, finDist_expect_bool]
    have hfalse : (d .play).pmf false = 1 - (d .play).pmf true := finDist_pmf_false_eq (d .play)
    have hT : (bigMatchGame.transition .play (twoAct true false)).expect
        (fun s' => bigMatchGame.stage (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 false))
          0 t (⟨.play, twoAct true false⟩ :: h) s') = 0 := by
      change (FinDist.pure BigMatchState.lose).expect _ = 0
      rw [FinDist.expect_pure]
      exact bigMatch_stage_lose _ t _
    have hF : (bigMatchGame.transition .play (twoAct false false)).expect
        (fun s' => bigMatchGame.stage (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 false))
          0 t (⟨.play, twoAct false false⟩ :: h) s') = (1 - (d .play).pmf true) ^ (t + 1) := by
      change (FinDist.pure BigMatchState.play).expect _ = _
      rw [FinDist.expect_pure]
      exact bigMatch_stage_stationary_false d t _
    rw [hT, hF, hfalse]
    ring

/-- **Strict Separation Theorem (Blackwell--Ferguson 1968):**
Every stationary strategy `σ₀(h, s) = d s` of Player 0 in `bigMatchGame` is held to arbitrarily
small long-run average payoff `≤ ε` (for every `ε > 0`) by a pure stationary reply `τ₁` of
Player 1. In particular, no stationary strategy can guarantee any positive value (let alone
the uniform value `1/2`), proving that history-dependent Mertens--Neyman strategies are
strictly necessary. -/
theorem bigMatchGame_no_optimal_stationary (d : BigMatchState → FinDist Bool) :
    ∀ ε : ℝ, 0 < ε → ∃ (τ₁ : Strategy BigMatchAction 1) (N : ℕ), 0 < N ∧
      ∀ n ≥ N, average (bigMatchGame.stream .play
        (twoPlayerProfile (fun _ s => d s) τ₁) 0) n ≤ ε := by
  intro ε hε
  let p := (d .play).pmf true
  have hp_nn : 0 ≤ p := (d .play).nonneg true
  have hp_le : p ≤ 1 := finDist_pmf_le_one (d .play) true
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · refine ⟨bigMatchPure1 true, 1, Nat.one_pos, fun n _ => ?_⟩
    unfold average Game.stream
    have hsum : (∑ t ∈ Finset.range n,
        bigMatchGame.stage (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 true)) 0 t [] .play)
        = 0 :=
      Finset.sum_eq_zero fun t _ => bigMatch_stage_stationary_zero d hp0.symm t []
    rw [hsum, zero_div]
    exact hε.le
  · let N : ℕ := Nat.ceil (1 / (p * ε)) + 1
    refine ⟨bigMatchPure1 false, N, Nat.succ_pos _, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos _) hn)
    have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
    have hsum_eq :
        (∑ t ∈ Finset.range n,
          bigMatchGame.stream .play (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 false)) 0 t)
        = (1 - p) * ∑ t ∈ Finset.range n, (1 - p) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold Game.stream
      rw [bigMatch_stage_stationary_false d t []]
      ring
    have hgeom : (∑ t ∈ Finset.range n, (1 - p) ^ t) * p = 1 - (1 - p) ^ n := by
      have := mul_geom_sum (1 - p) n
      linarith
    have hsum_le : (∑ t ∈ Finset.range n, (1 - p) ^ t) ≤ 1 / p := by
      rw [le_div_iff₀ hp_pos]
      have hpow_nn : 0 ≤ (1 - p) ^ n := pow_nonneg h1mp_nn n
      linarith
    have htot_le : (∑ t ∈ Finset.range n,
        bigMatchGame.stream .play (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 false)) 0 t)
        ≤ 1 / p := by
      rw [hsum_eq]
      have h1 : (1 - p) * ∑ t ∈ Finset.range n, (1 - p) ^ t ≤
          1 * ∑ t ∈ Finset.range n, (1 - p) ^ t :=
        mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun t _ => pow_nonneg h1mp_nn t)
      linarith
    unfold average
    have hdiv : (∑ t ∈ Finset.range n,
        bigMatchGame.stream .play (twoPlayerProfile (fun _ s => d s) (bigMatchPure1 false)) 0 t) /
          (n : ℝ) ≤ (1 / p) / (n : ℝ) :=
      div_le_div_of_nonneg_right htot_le hn_pos.le
    have hN_ge : 1 / (p * ε) ≤ (n : ℝ) := by
      have hc : 1 / (p * ε) ≤ (Nat.ceil (1 / (p * ε)) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / (p * ε)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (Nat.le_succ _) hn)
      exact le_trans hc hle
    have hpe : 0 < p * ε := mul_pos hp_pos hε
    have hfin : (1 / p) / (n : ℝ) ≤ ε := by
      rw [div_div, div_le_iff₀ (mul_pos hp_pos hn_pos)]
      have hmul := (div_le_iff₀ hpe).mp hN_ge
      linarith
    exact le_trans hdiv hfin

/-- Immediate corollary: no stationary strategy of Player 0 can guarantee `bigMatchVal` within
`ε = 1/4` at all sufficiently large horizons. -/
theorem bigMatchGame_no_stationary_guarantees_quarter (d : BigMatchState → FinDist Bool) :
    ¬ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      GuaranteesLower bigMatchGame (fun x => average x n) bigMatchVal (1 / 4) (fun _ s => d s) := by
  rintro ⟨N₁, _, hG⟩
  obtain ⟨τ₁, N₂, _, hτ⟩ := bigMatchGame_no_optimal_stationary d (1 / 8) (by norm_num)
  let n := max N₁ N₂
  have hlo := hG n (le_max_left _ _) .play τ₁
  have hhi := hτ n (le_max_right _ _)
  dsimp only [bigMatchVal] at hlo
  linarith

end BigMatch

end Uniform.Phase12.BenchmarkReceipts
