/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991UG2Bridge

/-!
# Schelling (1960) / Powell Absorbing Brinkmanship Game

This module formalizes an absorbing brinkmanship stochastic game modeled on Thomas C. Schelling
(1960), *The Strategy of Conflict* ("The Threat That Leaves Something to Chance", Ch. 8) and
Robert Powell (1987/1990), *Nuclear Deterrence Theory*, directly inside UNIFORM's
`Uniform.MathEconLib991.Game` and `StochasticBellman.Model` Bellman-verification engine.

## Model and Main Results

Two players (`defender`, `challenger`) interact in an active `crisis` state with four absorbing
outcomes (`defenderWins`, `challengerWins`, `compromise`, `disaster`):

* At `crisis`, each player chooses `false` (back down / retreat) or `true` (escalate / stand firm).
* Unilateral concession absorbs immediately into `defenderWins` `(1, 0)` or `challengerWins`
  `(0, 1)`; mutual concession absorbs into `compromise` `(1/2, 1/2)`.
* When both escalate `(true, true)`, the challenger holds the contested flow prize `1` for that
  stage (defender gets `0`), and an exogenous catastrophe occurs with exact rational probability
  `q ∈ [0, 1]` (absorbing into `disaster` with permanent flow payoff `(-D, -D)`, `D > 0`), while
  with probability `1 - q` the standoff continues in `crisis`.

Using `Game.discounted_le_of_bellman_superharmonic` (arbitrary history-dependent behavioral
deviations via `Function.update` and `deviation_iff`) and a period-2 one-round test deviation
`periodTwoTest` factoring through `h.length % 2`:

1. **Exact Deterrence Threshold:** `(alwaysEscalate, alwaysRetreat)` is a discounted Nash
   equilibrium over *all* arbitrary history-dependent behavioral strategies if and only if
   `q ≥ l / ((1 - l) * D)`.
2. **Exact Rational Witness (`D = 3`, `l = 1/4`, `β = 3/4`):**
   * Deterrence succeeds **iff** `q ≥ 1/9`.
   * Against the challenger's one-round `h.length % 2` brinkmanship test (`periodTwoTest`), the
     defender's escalation payoff is `(3/4) * (1 - 4q)`, which weakly exceeds capitulation (`0`)
     **iff** `q ≤ 1/4`.
   * Thus Schelling's exact rational credibility window is `q ∈ [1/9, 1/4]`:
     - `q = 1/6`: **credible and deterrent** (full discounted equilibrium; defender earns `1/4 > 0`
       against a one-round test).
     - `q = 1/12`: **deterrence fails** (challenger strictly gains `1/16 > 0` from `periodTwoTest`).
     - `q = 1`: **deterministic threat is non-credible** against a one-round test (defender earns
       `-9/4 < 0`).
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.SchellingEscalation

/-- The two crisis actors: the defender (threatening escalation) and the challenger. -/
inductive Player where
  | defender
  | challenger
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.defender, .challenger}
  complete i := by cases i <;> simp

/-- Five public states: the active `crisis` standoff and four absorbing resolutions. -/
inductive State where
  | crisis
  | defenderWins
  | challengerWins
  | compromise
  | disaster
  deriving DecidableEq, Repr

instance : Fintype State where
  elems := {.crisis, .defenderWins, .challengerWins, .compromise, .disaster}
  complete s := by cases s <;> simp

/-- State-dependent actions: binary back-down (`false`) vs escalate (`true`) in `crisis`, and the
unique stay action `Unit` in every absorbing state. -/
def Action : State → Player → Type
  | .crisis, _ => Bool
  | .defenderWins, _ => Unit
  | .challengerWins, _ => Unit
  | .compromise, _ => Unit
  | .disaster, _ => Unit

instance (s : State) (i : Player) : Fintype (Action s i) := by
  cases s <;> dsimp [Action] <;> infer_instance

instance (s : State) (i : Player) : DecidableEq (Action s i) := by
  cases s <;> dsimp [Action] <;> infer_instance

instance (s : State) (i : Player) : Nonempty (Action s i) := by
  cases s with
  | crisis => exact ⟨false⟩
  | defenderWins => exact ⟨()⟩
  | challengerWins => exact ⟨()⟩
  | compromise => exact ⟨()⟩
  | disaster => exact ⟨()⟩

/-- Exogenous brinkmanship risk distribution: absorbs into `disaster` with probability `q` and
remains in `crisis` with probability `1 - q`. -/
def crisisRiskDist (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FinDist State where
  pmf s :=
    match s with
    | .disaster => (q : ℝ)
    | .crisis => 1 - (q : ℝ)
    | _ => 0
  nonneg s := by
    cases s <;> dsimp only
    · have : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
      linarith
    · norm_num
    · norm_num
    · norm_num
    · exact_mod_cast hq0
  sum_one := by
    change (∑ s ∈ ({.crisis, .defenderWins, .challengerWins, .compromise, .disaster} :
      Finset State), (match s with
        | .disaster => (q : ℝ)
        | .crisis => 1 - (q : ℝ)
        | _ => 0)) = 1
    simp [Finset.sum_insert, Finset.sum_singleton]

/-- Expectation under `crisisRiskDist q` is `(1 - q) * f crisis + q * f disaster`. -/
@[simp]
lemma expect_crisisRiskDist (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : State → ℝ) :
    (crisisRiskDist q hq0 hq1).expect f =
      (1 - (q : ℝ)) * f .crisis + (q : ℝ) * f .disaster := by
  unfold FinDist.expect crisisRiskDist
  dsimp only
  change (∑ s ∈ ({.crisis, .defenderWins, .challengerWins, .compromise, .disaster} :
    Finset State), (match s with
      | .disaster => (q : ℝ)
      | .crisis => 1 - (q : ℝ)
      | _ => 0) * f s) = (1 - (q : ℝ)) * f .crisis + (q : ℝ) * f .disaster
  simp [Finset.sum_insert, Finset.sum_singleton]

/-- Transition law of the Schelling/Powell absorbing brinkmanship game. -/
def schellingTransition (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : State) (a : JointAction Action s) : FinDist State :=
  match s with
  | .crisis =>
      match a .defender, a .challenger with
      | true, false => FinDist.pure .defenderWins
      | false, true => FinDist.pure .challengerWins
      | false, false => FinDist.pure .compromise
      | true, true => crisisRiskDist q hq0 hq1
  | .defenderWins => FinDist.pure .defenderWins
  | .challengerWins => FinDist.pure .challengerWins
  | .compromise => FinDist.pure .compromise
  | .disaster => FinDist.pure .disaster

/-- Absorbing payoff table for the four terminal states (catastrophe cost `D`). -/
def absorbingPayoff (D : ℚ) (s : State) (i : Player) : ℚ :=
  match s, i with
  | .defenderWins, .defender => 1
  | .defenderWins, .challenger => 0
  | .challengerWins, .defender => 0
  | .challengerWins, .challenger => 1
  | .compromise, _ => 1 / 2
  | .disaster, _ => -D
  | .crisis, _ => 0

/-- Exact rational stage payoffs of the Schelling/Powell absorbing brinkmanship game. -/
def schellingPayoff (D : ℚ) (s : State) (i : Player) (a : JointAction Action s) : ℚ :=
  match s with
  | .crisis =>
      match a .defender, a .challenger with
      | true, false => match i with | .defender => 1 | .challenger => 0
      | false, true => match i with | .defender => 0 | .challenger => 1
      | false, false => 1 / 2
      | true, true => match i with | .defender => 0 | .challenger => 1
  | .defenderWins => absorbingPayoff D .defenderWins i
  | .challengerWins => absorbingPayoff D .challengerWins i
  | .compromise => absorbingPayoff D .compromise i
  | .disaster => absorbingPayoff D .disaster i

/-- The Schelling (1960) / Powell absorbing brinkmanship game as a `Uniform.MathEconLib991.Game`. -/
def schellingGame (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Game Action :=
  Game.ofRat (transition := schellingTransition q hq0 hq1) (payoff := schellingPayoff D)

/-- Concrete benchmark instance with catastrophe cost `D = 3`. -/
def schellingWitnessGame (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Game Action :=
  schellingGame q 3 hq0 hq1

/-- Discounted Nash equilibrium at initial state `s` and first-stage weight `l`, expressed via
UNIFORM's unilateral-deviation condition `(∀ j, j ≠ i → τ j = σ j)` (`deviation_iff`). -/
def IsDiscountedNash (G : Game Action) (l : ℝ) (s : State) (σ : Profile Action) : Prop :=
  ∀ (i : Player) (τ : Profile Action),
    (∀ j, j ≠ i → τ j = σ j) →
    discounted (G.stream s τ i) l ≤ discounted (G.stream s σ i) l

/-- Equivalence between `IsDiscountedNash` and `Function.update σ i ρ` via `deviation_iff`. -/
theorem isDiscountedNash_iff_update (G : Game Action) (l : ℝ) (s : State) (σ : Profile Action) :
    IsDiscountedNash G l s σ ↔
      ∀ (i : Player) (ρ : Strategy Action i),
        discounted (G.stream s (Function.update σ i ρ) i) l ≤
          discounted (G.stream s σ i) l := by
  constructor
  · intro h i ρ
    exact h i (Function.update σ i ρ) ((deviation_iff σ (Function.update σ i ρ) i).mpr ⟨ρ, rfl⟩)
  · intro h i τ hdev
    obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
    exact h i ρ

/-! ## Strategies: Deterrence Profile and Period-2 (`h.length % 2`) Brinkmanship Test -/

/-- Defender strategy that always escalates / stands firm in `crisis`. -/
def alwaysEscalate : Strategy Action .defender :=
  fun _ s =>
    match s with
    | .crisis => FinDist.pure true
    | .defenderWins => FinDist.pure ()
    | .challengerWins => FinDist.pure ()
    | .compromise => FinDist.pure ()
    | .disaster => FinDist.pure ()

/-- Challenger strategy that immediately retreats / backs down in `crisis`. -/
def alwaysRetreat : Strategy Action .challenger :=
  fun _ s =>
    match s with
    | .crisis => FinDist.pure false
    | .defenderWins => FinDist.pure ()
    | .challengerWins => FinDist.pure ()
    | .compromise => FinDist.pure ()
    | .disaster => FinDist.pure ()

/-- Deterrence strategy profile `(alwaysEscalate, alwaysRetreat)`. -/
def escalationProfile : Profile Action
  | .defender => alwaysEscalate
  | .challenger => alwaysRetreat

/-- Period-2 one-round brinkmanship test strategy for the challenger factoring exclusively through
`h.length % 2`: presses (`true`) on even histories (`h.length % 2 = 0`) and retreats (`false`) on
odd histories (`h.length % 2 = 1`). -/
def periodTwoTest : Strategy Action .challenger :=
  fun h s =>
    match s with
    | .crisis => if h.length % 2 = 0 then FinDist.pure true else FinDist.pure false
    | .defenderWins => FinDist.pure ()
    | .challengerWins => FinDist.pure ()
    | .compromise => FinDist.pure ()
    | .disaster => FinDist.pure ()

/-- `periodTwoTest` depends on history exclusively via `h.length % 2`. -/
theorem periodTwoTest_phase_invariant {h₁ h₂ : History Action}
    (hlen : h₁.length % 2 = h₂.length % 2) (s : State) :
    periodTwoTest h₁ s = periodTwoTest h₂ s := by
  cases s <;> simp [periodTwoTest, hlen]

/-- Stationary phase profile corresponding to `escalationProfile` (with trivial phase `Unit`). -/
def escalationPhaseProfile : Game.PhaseProfile Action Unit :=
  fun i s _ => escalationProfile i [] s

lemma escalationProfile_opponentsFactor (i : Player) :
    Game.OpponentsFactorThroughPhase escalationProfile i (fun _ => ())
      (escalationPhaseProfile.opponents i) := by
  intro j _ h s
  cases j <;> cases s <;> rfl

/-- Induced one-player `StochasticBellman.Model` on `(State × Unit)` for player `i` facing the
fixed `escalationProfile` opponent. -/
def escalationMDP (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : Player) :
    StochasticBellman.Model (State × Unit) (Σ s : State, Action s i) :=
  (schellingGame q D hq0 hq1).onePlayerMDP i id (escalationPhaseProfile.opponents i)

/-! ## Absorbing-state constancy and equilibrium path streams -/

lemma stage_absorbing_const (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : Profile Action) (i : Player) (t : ℕ) (h : History Action)
    {s : State} (hs : s ≠ .crisis) :
    (schellingGame q D hq0 hq1).stage σ i t h s = (absorbingPayoff D s i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction Action s,
        ((schellingGame q D hq0 hq1).stageGame s).payoff i a = (absorbingPayoff D s i : ℝ) := by
      intro a
      cases s with
      | crisis => exact absurd rfl hs
      | defenderWins => rfl
      | challengerWins => rfl
      | compromise => rfl
      | disaster => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction Action s,
        ((schellingGame q D hq0 hq1).transition s a).expect
            (fun s' => (schellingGame q D hq0 hq1).stage σ i n (⟨s, a⟩ :: h) s') =
          (absorbingPayoff D s i : ℝ) := by
      intro a
      have htr : (schellingGame q D hq0 hq1).transition s a = FinDist.pure s := by
        cases s with
        | crisis => exact absurd rfl hs
        | defenderWins => rfl
        | challengerWins => rfl
        | compromise => rfl
        | disaster => rfl
      rw [htr, FinDist.expect_pure]
      exact ih (⟨s, a⟩ :: h)
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-- Action profile `(true, false)` at `crisis` (defender escalates, challenger retreats). -/
def escalateRetreatAct : JointAction Action .crisis
  | .defender => true
  | .challenger => false

/-- Action profile `(true, true)` at `crisis` (both escalate / standoff). -/
def bothEscalateAct : JointAction Action .crisis
  | .defender => true
  | .challenger => true

lemma jointLaw_escalationProfile_crisis (h : History Action) :
    jointLaw escalationProfile h .crisis = FinDist.pure escalateRetreatAct := by
  have hp : escalationProfile =
      fun j _ s => FinDist.pure (match s, j with
        | .crisis, .defender => true
        | .crisis, .challenger => false
        | .defenderWins, _ => ()
        | .challengerWins, _ => ()
        | .compromise, _ => ()
        | .disaster, _ => ()) := by
    funext j h' s
    cases j <;> cases s <;> rfl
  rw [hp, jointLaw_pure]
  congr 1
  funext j
  cases j <;> rfl

/-- On-path stream under `escalationProfile` from `crisis`: constantly `1` for defender and `0`
for challenger. -/
theorem escalationProfile_stream_crisis (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : Player) (t : ℕ) :
    (schellingGame q D hq0 hq1).stream .crisis escalationProfile i t =
      (match i with | .defender => (1 : ℝ) | .challenger => 0) := by
  cases t with
  | zero =>
    unfold Game.stream Game.stage
    rw [jointLaw_escalationProfile_crisis, FinDist.expect_pure]
    cases i <;>
      simp [schellingGame, Game.ofRat, schellingPayoff, escalateRetreatAct]
  | succ n =>
    unfold Game.stream
    rw [Game.stage_succ, jointLaw_escalationProfile_crisis, FinDist.expect_pure]
    have htr : (schellingGame q D hq0 hq1).transition .crisis escalateRetreatAct =
        FinDist.pure .defenderWins := by
      simp [schellingGame, Game.ofRat, schellingTransition, escalateRetreatAct]
    rw [htr, FinDist.expect_pure]
    rw [stage_absorbing_const q D hq0 hq1 escalationProfile i n _ (by decide)]
    cases i <;> simp [absorbingPayoff]

/-- Exact discounted on-path payoffs under `escalationProfile` from `crisis`: `(1, 0)`. -/
theorem escalationProfile_discounted_crisis (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted ((schellingGame q D hq0 hq1).stream .crisis escalationProfile .defender) l = 1 ∧
    discounted ((schellingGame q D hq0 hq1).stream .crisis escalationProfile .challenger) l =
      0 := by
  constructor
  · have hfn : (schellingGame q D hq0 hq1).stream .crisis escalationProfile .defender =
        fun _ => (1 : ℝ) :=
      funext fun t => escalationProfile_stream_crisis q D hq0 hq1 .defender t
    rw [hfn]
    exact discounted_const 1 l hl0 hl1
  · have hfn : (schellingGame q D hq0 hq1).stream .crisis escalationProfile .challenger =
        fun _ => (0 : ℝ) :=
      funext fun t => escalationProfile_stream_crisis q D hq0 hq1 .challenger t
    rw [hfn]
    exact discounted_const 0 l hl0 hl1

/-! ## Bellman Superharmonic Verification for Arbitrary History-Dependent Deviators -/

/-- Bellman superharmonic value table for player `i` under `escalationProfile`:
`(1, 0)` at `crisis` and the exact absorbing payoffs elsewhere. -/
def bellmanTable (D : ℚ) (i : Player) : State × Unit → ℝ
  | (.crisis, _) => match i with | .defender => 1 | .challenger => 0
  | (s, _) => (absorbingPayoff D s i : ℝ)

lemma mdpJointLaw_defender_crisis (a : Bool) :
    Game.mdpJointLaw (escalationPhaseProfile.opponents .defender) .crisis () a =
      FinDist.pure (fun j : Player => match j with | .defender => a | .challenger => false) := by
  have h : Game.mdpJointLaw (escalationPhaseProfile.opponents .defender) .crisis () a =
      FinDist.productD (fun j : Player =>
        FinDist.pure (match j with | .defender => a | .challenger => false)) := by
    unfold Game.mdpJointLaw
    congr 1
    funext j
    cases j
    · ext x
      simp [FinDist.pure]
    · ext x
      simp [Game.PhaseProfile.opponents, escalationPhaseProfile, escalationProfile,
        alwaysRetreat, FinDist.pure]
  rw [h, FinDist.productD_pure]
  ext b
  unfold FinDist.pure
  dsimp only
  split_ifs <;> first | rfl | contradiction

lemma mdpJointLaw_challenger_crisis (a : Bool) :
    Game.mdpJointLaw (escalationPhaseProfile.opponents .challenger) .crisis () a =
      FinDist.pure (fun j : Player => match j with | .defender => true | .challenger => a) := by
  have h : Game.mdpJointLaw (escalationPhaseProfile.opponents .challenger) .crisis () a =
      FinDist.productD (fun j : Player =>
        FinDist.pure (match j with | .defender => true | .challenger => a)) := by
    unfold Game.mdpJointLaw
    congr 1
    funext j
    cases j
    · ext x
      simp [Game.PhaseProfile.opponents, escalationPhaseProfile, escalationProfile,
        alwaysEscalate, FinDist.pure]
    · ext x
      simp [FinDist.pure]
  rw [h, FinDist.productD_pure]
  ext b
  unfold FinDist.pure
  dsimp only
  split_ifs <;> first | rfl | contradiction

/-- Defender's Bellman table is normalized Bellman-superharmonic for all `0 < l ≤ 1`. -/
theorem bellmanTable_defender_superharmonic (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (x : State × Unit) :
    l * StochasticBellman.bellman (escalationMDP q D hq0 hq1 .defender)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * bellmanTable D .defender y) x ≤
      bellmanTable D .defender x := by
  classical
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ hl0 hl1]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le ((escalationMDP q D hq0 hq1 .defender).available x) _ fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore (escalationMDP q D hq0 hq1 .defender) l
      (bellmanTable D .defender) (s, ()) ⟨s, a⟩ ≤ bellmanTable D .defender (s, ())
  unfold StochasticBellman.normalizedScore escalationMDP
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  cases s with
  | crisis =>
    rw [mdpJointLaw_defender_crisis a, FinDist.expect_pure, FinDist.expect_bind,
      FinDist.expect_pure, FinDist.expect_map]
    cases a
    · simp only [schellingGame, Game.ofRat, schellingPayoff, schellingTransition,
        FinDist.expect_pure, bellmanTable, absorbingPayoff]
      push_cast
      linarith
    · simp only [schellingGame, Game.ofRat, schellingPayoff, schellingTransition,
        FinDist.expect_pure, bellmanTable, absorbingPayoff]
      push_cast
      linarith
  | defenderWins =>
    have hconst : ∀ b : JointAction Action .defenderWins,
        ((schellingGame q D hq0 hq1).stageGame .defenderWins).payoff .defender b = 1 :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .defenderWins,
        (((schellingGame q D hq0 hq1).transition .defenderWins b).map fun s' => (s', ())).expect
          (bellmanTable D .defender) = 1 := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.defenderWins).expect _ = 1
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith
  | challengerWins =>
    have hconst : ∀ b : JointAction Action .challengerWins,
        ((schellingGame q D hq0 hq1).stageGame .challengerWins).payoff .defender b = 0 :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .challengerWins,
        (((schellingGame q D hq0 hq1).transition .challengerWins b).map fun s' => (s', ())).expect
          (bellmanTable D .defender) = 0 := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.challengerWins).expect _ = 0
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith
  | compromise =>
    have hconst : ∀ b : JointAction Action .compromise,
        ((schellingGame q D hq0 hq1).stageGame .compromise).payoff .defender b = (1 / 2 : ℝ) :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .compromise,
        (((schellingGame q D hq0 hq1).transition .compromise b).map fun s' => (s', ())).expect
          (bellmanTable D .defender) = (1 / 2 : ℝ) := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.compromise).expect _ = (1 / 2 : ℝ)
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith
  | disaster =>
    have hconst : ∀ b : JointAction Action .disaster,
        ((schellingGame q D hq0 hq1).stageGame .disaster).payoff .defender b = -(D : ℝ) :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .disaster,
        (((schellingGame q D hq0 hq1).transition .disaster b).map fun s' => (s', ())).expect
          (bellmanTable D .defender) = -(D : ℝ) := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.disaster).expect _ = -(D : ℝ)
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith

/-- Challenger's Bellman table is normalized Bellman-superharmonic whenever
`l ≤ (1 - l) * q * D`. -/
theorem bellmanTable_challenger_superharmonic (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (hThresh : l ≤ (1 - l) * (q : ℝ) * (D : ℝ))
    (x : State × Unit) :
    l * StochasticBellman.bellman (escalationMDP q D hq0 hq1 .challenger)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * bellmanTable D .challenger y) x ≤
      bellmanTable D .challenger x := by
  classical
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ hl0 hl1]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le ((escalationMDP q D hq0 hq1 .challenger).available x) _ fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore (escalationMDP q D hq0 hq1 .challenger) l
      (bellmanTable D .challenger) (s, ()) ⟨s, a⟩ ≤ bellmanTable D .challenger (s, ())
  unfold StochasticBellman.normalizedScore escalationMDP
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  cases s with
  | crisis =>
    rw [mdpJointLaw_challenger_crisis a, FinDist.expect_pure, FinDist.expect_bind,
      FinDist.expect_pure, FinDist.expect_map]
    cases a
    · simp only [schellingGame, Game.ofRat, schellingPayoff, schellingTransition,
        FinDist.expect_pure, bellmanTable, absorbingPayoff]
      norm_num
    · simp only [schellingGame, Game.ofRat, schellingPayoff, schellingTransition,
        expect_crisisRiskDist, bellmanTable, absorbingPayoff]
      push_cast
      linarith
  | defenderWins =>
    have hconst : ∀ b : JointAction Action .defenderWins,
        ((schellingGame q D hq0 hq1).stageGame .defenderWins).payoff .challenger b = 0 :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .defenderWins,
        (((schellingGame q D hq0 hq1).transition .defenderWins b).map fun s' => (s', ())).expect
          (bellmanTable D .challenger) = 0 := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.defenderWins).expect _ = 0
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith
  | challengerWins =>
    have hconst : ∀ b : JointAction Action .challengerWins,
        ((schellingGame q D hq0 hq1).stageGame .challengerWins).payoff .challenger b = 1 :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .challengerWins,
        (((schellingGame q D hq0 hq1).transition .challengerWins b).map fun s' => (s', ())).expect
          (bellmanTable D .challenger) = 1 := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.challengerWins).expect _ = 1
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith
  | compromise =>
    have hconst : ∀ b : JointAction Action .compromise,
        ((schellingGame q D hq0 hq1).stageGame .compromise).payoff .challenger b = (1 / 2 : ℝ) :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .compromise,
        (((schellingGame q D hq0 hq1).transition .compromise b).map fun s' => (s', ())).expect
          (bellmanTable D .challenger) = (1 / 2 : ℝ) := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.compromise).expect _ = (1 / 2 : ℝ)
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith
  | disaster =>
    have hconst : ∀ b : JointAction Action .disaster,
        ((schellingGame q D hq0 hq1).stageGame .disaster).payoff .challenger b = -(D : ℝ) :=
      fun _ => by simp [schellingGame, Game.ofRat, schellingPayoff, absorbingPayoff]
    have hnext : ∀ b : JointAction Action .disaster,
        (((schellingGame q D hq0 hq1).transition .disaster b).map fun s' => (s', ())).expect
          (bellmanTable D .challenger) = -(D : ℝ) := by
      intro b
      rw [FinDist.expect_map]
      change (FinDist.pure State.disaster).expect _ = -(D : ℝ)
      rw [FinDist.expect_pure]
      simp [bellmanTable, absorbingPayoff]
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const, FinDist.expect_bind,
      FinDist.expect_congr _ hnext, FinDist.expect_const]
    simp only [bellmanTable, absorbingPayoff]
    push_cast
    linarith

/-! ## Exact Payoff of the Period-2 One-Round Brinkmanship Test (`periodTwoTest`) -/

/-- Profile where the defender always escalates and the challenger executes the one-round
`h.length % 2` brinkmanship test `periodTwoTest`. -/
def testProfile : Profile Action :=
  Function.update escalationProfile .challenger periodTwoTest

lemma jointLaw_testProfile_crisis_even {h : History Action} (heven : h.length % 2 = 0) :
    jointLaw testProfile h .crisis = FinDist.pure bothEscalateAct := by
  have hlaw : jointLaw testProfile h .crisis =
      FinDist.productD (fun j : Player => FinDist.pure (bothEscalateAct j)) := by
    unfold jointLaw
    congr 1
    funext j
    cases j
    · rfl
    · simp [testProfile, periodTwoTest, heven, bothEscalateAct]
  rw [hlaw, FinDist.productD_pure]

lemma jointLaw_testProfile_crisis_odd {h : History Action} (hodd : h.length % 2 ≠ 0) :
    jointLaw testProfile h .crisis = FinDist.pure escalateRetreatAct := by
  have hlaw : jointLaw testProfile h .crisis =
      FinDist.productD (fun j : Player => FinDist.pure (escalateRetreatAct j)) := by
    unfold jointLaw
    congr 1
    funext j
    cases j
    · rfl
    · simp [testProfile, periodTwoTest, hodd, escalateRetreatAct]
  rw [hlaw, FinDist.productD_pure]

lemma testProfile_stage_crisis_odd (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : Player) (t : ℕ) {h : History Action} (hodd : h.length % 2 ≠ 0) :
    (schellingGame q D hq0 hq1).stage testProfile i t h .crisis =
      (match i with | .defender => (1 : ℝ) | .challenger => 0) := by
  cases t with
  | zero =>
    unfold Game.stage
    rw [jointLaw_testProfile_crisis_odd hodd, FinDist.expect_pure]
    cases i <;> simp [schellingGame, Game.ofRat, schellingPayoff, escalateRetreatAct]
  | succ n =>
    rw [Game.stage_succ, jointLaw_testProfile_crisis_odd hodd, FinDist.expect_pure]
    have htr : (schellingGame q D hq0 hq1).transition .crisis escalateRetreatAct =
        FinDist.pure .defenderWins := by
      simp [schellingGame, Game.ofRat, schellingTransition, escalateRetreatAct]
    rw [htr, FinDist.expect_pure]
    rw [stage_absorbing_const q D hq0 hq1 testProfile i n _ (by decide)]
    cases i <;> simp [absorbingPayoff]

/-- Exact stream under `testProfile` from `crisis`:
stage `0` pays `(0, 1)`; every subsequent stage `t + 1` pays `((1 - q) - q * D, -q * D)`. -/
theorem testProfile_stream_crisis (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (i : Player) (t : ℕ) :
    (schellingGame q D hq0 hq1).stream .crisis testProfile i t =
      match t, i with
      | 0, .defender => 0
      | 0, .challenger => 1
      | _ + 1, .defender => (1 - (q : ℝ)) - (q : ℝ) * (D : ℝ)
      | _ + 1, .challenger => -((q : ℝ) * (D : ℝ)) := by
  cases t with
  | zero =>
    unfold Game.stream Game.stage
    rw [jointLaw_testProfile_crisis_even (by simp), FinDist.expect_pure]
    cases i <;> simp [schellingGame, Game.ofRat, schellingPayoff, bothEscalateAct]
  | succ n =>
    unfold Game.stream
    rw [Game.stage_succ, jointLaw_testProfile_crisis_even (by simp), FinDist.expect_pure]
    have htr : (schellingGame q D hq0 hq1).transition .crisis bothEscalateAct =
        crisisRiskDist q hq0 hq1 := by
      simp [schellingGame, Game.ofRat, schellingTransition, bothEscalateAct]
    rw [htr, expect_crisisRiskDist]
    have hodd : (⟨State.crisis, bothEscalateAct⟩ :: ([] : History Action)).length % 2 ≠ 0 := by
      simp
    rw [testProfile_stage_crisis_odd q D hq0 hq1 i n hodd,
      stage_absorbing_const q D hq0 hq1 testProfile i n _ (by decide)]
    cases i
    · simp [absorbingPayoff]
      ring
    · simp [absorbingPayoff]

/-- Exact discounted payoffs under `testProfile` (`periodTwoTest` vs `alwaysEscalate`):
* Challenger gets `l - (1 - l) * q * D`.
* Defender gets `(1 - l) * (1 - q * (1 + D))`. -/
theorem testProfile_discounted_crisis (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    discounted ((schellingGame q D hq0 hq1).stream .crisis testProfile .challenger) l =
      l - (1 - l) * (q : ℝ) * (D : ℝ) ∧
    discounted ((schellingGame q D hq0 hq1).stream .crisis testProfile .defender) l =
      (1 - l) * (1 - (q : ℝ) * (1 + (D : ℝ))) := by
  let G := schellingGame q D hq0 hq1
  constructor
  · rw [StochasticBellman.discounted_eq_one_step
      (B := G.payoffBound) (fun t => G.abs_stream_le_payoffBound .crisis testProfile .challenger t)
      hl0 (le_of_lt hl1)]
    have h0 : G.stream .crisis testProfile .challenger 0 = 1 :=
      testProfile_stream_crisis q D hq0 hq1 .challenger 0
    have htail : tail (G.stream .crisis testProfile .challenger) =
        fun _ => -((q : ℝ) * (D : ℝ)) :=
      funext fun t => testProfile_stream_crisis q D hq0 hq1 .challenger (t + 1)
    rw [h0, htail, discounted_const _ l hl0 hl1]
    ring
  · rw [StochasticBellman.discounted_eq_one_step
      (B := G.payoffBound) (fun t => G.abs_stream_le_payoffBound .crisis testProfile .defender t)
      hl0 (le_of_lt hl1)]
    have h0 : G.stream .crisis testProfile .defender 0 = 0 :=
      testProfile_stream_crisis q D hq0 hq1 .defender 0
    have htail : tail (G.stream .crisis testProfile .defender) =
        fun _ => (1 - (q : ℝ)) - (q : ℝ) * (D : ℝ) :=
      funext fun t => testProfile_stream_crisis q D hq0 hq1 .defender (t + 1)
    rw [h0, htail, discounted_const _ l hl0 hl1]
    ring

/-! ## Exact Credibility & Deterrence Threshold Theorems -/

/-- **General Schelling/Powell Threshold Theorem.**
For any exogenous disaster probability `q ∈ [0, 1]`, catastrophe cost `D > 0`, and discount
weight `l ∈ (0, 1)`, the escalation deterrence profile `(alwaysEscalate, alwaysRetreat)` is a
discounted Nash equilibrium over *all* arbitrary history-dependent behavioral strategies if and
only if `q ≥ l / ((1 - l) * D)`. -/
theorem escalation_equilibrium_iff (q D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hD : 0 < D)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsDiscountedNash (schellingGame q D hq0 hq1) l .crisis escalationProfile ↔
      l / ((1 - l) * (D : ℝ)) ≤ (q : ℝ) := by
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hden : 0 < (1 - l) * (D : ℝ) := mul_pos (sub_pos.mpr hl1) hDreal
  rw [isDiscountedNash_iff_update]
  constructor
  · intro hEq
    have htest := hEq .challenger periodTwoTest
    have hbase := (escalationProfile_discounted_crisis q D hq0 hq1 hl0 hl1).2
    have hdev := (testProfile_discounted_crisis q D hq0 hq1 hl0 hl1).1
    change discounted ((schellingGame q D hq0 hq1).stream .crisis testProfile .challenger) l ≤
        discounted ((schellingGame q D hq0 hq1).stream .crisis escalationProfile .challenger) l
      at htest
    rw [hdev, hbase] at htest
    rw [div_le_iff₀ hden]
    linarith
  · intro hq i ρ
    have hThresh : l ≤ (1 - l) * (q : ℝ) * (D : ℝ) := by
      have hmul := (div_le_iff₀ hden).mp hq
      linarith
    have hbase := escalationProfile_discounted_crisis q D hq0 hq1 hl0 hl1
    cases i with
    | defender =>
      rw [hbase.1]
      have hbell := (schellingGame q D hq0 hq1).discounted_le_of_bellman_superharmonic
        (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
        (escalationProfile_opponentsFactor .defender) ρ hl0 (le_of_lt hl1)
        (bellmanTable_defender_superharmonic q D hq0 hq1 hl0 (le_of_lt hl1)) .crisis
      simpa [bellmanTable] using hbell
    | challenger =>
      rw [hbase.2]
      have hbell := (schellingGame q D hq0 hq1).discounted_le_of_bellman_superharmonic
        (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
        (escalationProfile_opponentsFactor .challenger) ρ hl0 (le_of_lt hl1)
        (bellmanTable_challenger_superharmonic q D hq0 hq1 hl0 (le_of_lt hl1) hThresh) .crisis
      simpa [bellmanTable] using hbell

/-- **Exact Rational Witness Deterrence Threshold (`D = 3`, `l = 1/4`, `β = 3/4`):**
the escalation threat deters all history-dependent deviations iff `1/9 ≤ q`. -/
theorem witness_deterrence_threshold_iff (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsDiscountedNash (schellingWitnessGame q hq0 hq1) (1 / 4) .crisis escalationProfile ↔
      (1 / 9 : ℚ) ≤ q := by
  rw [schellingWitnessGame, escalation_equilibrium_iff q 3 hq0 hq1 (by norm_num)
    (by norm_num) (by norm_num)]
  constructor <;> intro h
  · have hr : ((1 / 9 : ℚ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_le.mp hr
  · have hr : ((1 / 9 : ℚ) : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    linarith

/-- **Defender Risk-Credibility Threshold (`D = 3`, `l = 1/4`, `β = 3/4`):**
against the challenger's one-round `h.length % 2` brinkmanship test (`periodTwoTest`), the
defender's discounted payoff is `(3/4) * (1 - 4q)`, which weakly exceeds capitulation (`0`)
iff `q ≤ 1/4`. -/
theorem witness_defender_credible_against_test_iff (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ discounted ((schellingWitnessGame q hq0 hq1).stream .crisis testProfile .defender)
        (1 / 4) ↔
      q ≤ (1 / 4 : ℚ) := by
  have hdef := (testProfile_discounted_crisis q 3 hq0 hq1
    (l := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2
  change 0 ≤ discounted ((schellingGame q 3 hq0 hq1).stream .crisis testProfile .defender)
      (1 / 4) ↔ _
  rw [hdef]
  constructor <;> intro h
  · have hr : (q : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      push_cast
      linarith
    exact Rat.cast_le.mp hr
  · have hr : (q : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr h
    push_cast at hr
    linarith

/-- **Headline Schelling (1960) Credibility-Window Witness Theorem (`q ∈ [1/9, 1/4]`):**
1. At `q = 1/6 ∈ [1/9, 1/4]`, the escalation threat is both a full discounted Nash equilibrium
   (deterrent against every history-dependent strategy) and strictly risk-credible against a
   one-round test (defender payoff `1/4 > 0`).
2. At `q = 1/12 < 1/9`, deterrence fails (`periodTwoTest` yields challenger payoff `1/16 > 0`).
3. At `q = 1 > 1/4`, a deterministic catastrophe threat is non-credible against a one-round test
   (defender payoff `-9/4 < 0`). -/
theorem witness_schelling_credibility_window :
    IsDiscountedNash (schellingWitnessGame (1 / 6) (by norm_num) (by norm_num))
      (1 / 4) .crisis escalationProfile ∧
    discounted ((schellingWitnessGame (1 / 6) (by norm_num) (by norm_num)).stream
      .crisis testProfile .defender) (1 / 4) = 1 / 4 ∧
    ¬ IsDiscountedNash (schellingWitnessGame (1 / 12) (by norm_num) (by norm_num))
      (1 / 4) .crisis escalationProfile ∧
    discounted ((schellingWitnessGame (1 / 12) (by norm_num) (by norm_num)).stream
      .crisis testProfile .challenger) (1 / 4) = 1 / 16 ∧
    discounted ((schellingWitnessGame 1 (by norm_num) (by norm_num)).stream
      .crisis testProfile .defender) (1 / 4) = -(9 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (witness_deterrence_threshold_iff (1 / 6) (by norm_num) (by norm_num)).mpr (by norm_num)
  · have h := (testProfile_discounted_crisis (1 / 6) 3 (by norm_num) (by norm_num)
      (l := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2
    change discounted ((schellingGame (1 / 6) 3 _ _).stream .crisis testProfile .defender)
        (1 / 4) = 1 / 4
    rw [h]
    norm_num
  · rw [witness_deterrence_threshold_iff (1 / 12) (by norm_num) (by norm_num)]
    norm_num
  · have h := (testProfile_discounted_crisis (1 / 12) 3 (by norm_num) (by norm_num)
      (l := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).1
    change discounted ((schellingGame (1 / 12) 3 _ _).stream .crisis testProfile .challenger)
        (1 / 4) = 1 / 16
    rw [h]
    norm_num
  · have h := (testProfile_discounted_crisis 1 3 (by norm_num) (by norm_num)
      (l := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).2
    change discounted ((schellingGame 1 3 _ _).stream .crisis testProfile .defender)
        (1 / 4) = -(9 / 4)
    rw [h]
    norm_num

end Uniform.Examples.SchellingEscalation
