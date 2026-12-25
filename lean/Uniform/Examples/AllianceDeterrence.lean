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
# Three-Player NATO-Style Extended Deterrence Game (`AllianceDeterrence`)

This module formalizes a three-player extended-deterrence stochastic game (`challenger`, `target`,
`ally`), modeled on Schelling (1966), *Arms and Influence*, Huth (1988), and Fearon (1994),
directly inside UNIFORM's `Uniform.MathEconLib991.Game` and `StochasticBellman.Model` engine.

## Model and Main Results

Four public states (`peace`, `attack`, `defended`, `conquered`):
* At `peace`, `challenger` chooses `false` (Hold status quo -> stays in `peace`, stage reward
  `(0, 1, 1)`) or `true` (Invade -> transitions to `attack`, stage reward `(0, 0, 0)`).
* At `attack`, `target` chooses `true` (Resist) vs `false` (Yield), and `ally` simultaneously
  chooses `true` (Honor Article 5 / Defend) vs `false` (Abandon):
  - `(Resist, Defend)` absorbs into `defended` with permanent payoffs `(-1, 1/2, -cA)`.
  - `(Resist, Abandon)` absorbs into `conquered` with stage payoff `(1, -2, -R)` and absorbing
    payoffs `(1, -1, -R)`.
  - `(Yield, _)` absorbs into `conquered` with permanent payoffs `(1, -1, -R)`.

Here `cA > 0` is the ally's military defense cost and `R ≥ 0` is the ally's reputational /
alliance-credibility stake lost upon abandonment.

We prove (over *all* arbitrary history-dependent behavioral strategies via `deviation_iff`,
`Function.update`, and `Game.discounted_le_of_bellman_superharmonic`):
1. **Exact NATO Credibility Threshold (`nato_credible_iff`):** The extended-deterrence profile
   `natoProfile = (Hold, Resist, Defend)` is a subgame-perfect discounted equilibrium (`IsSPE`)
   at `l ∈ (0, 1)` **if and only if** `cA ≤ R`.
2. **Exact Rational Witness (`cA = 1/2`, `l = 1/4`, `β = 3/4`):**
   * `natoProfile` is an SPE **iff** `1/2 ≤ R`.
   * **Credible defense witness (`R = 3/4 ≥ 1/2`):** `natoProfile` is an SPE deterring invasion
     with on-path payoffs `(0, 1, 1)` (at `attack`, defending pays `-1/2 > -3/4`).
   * **Cheap-talk witness (`R = 1/4 < 1/2`):** `natoProfile` fails SPE (ally gains `+1/4` by
     abandoning at `attack`), while `cheapTalkCollapseProfile = (Invade, Yield, Abandon)` IS an
     SPE resulting in conquest with discounted payoffs `(3/4, -3/4, -3/16)`.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.AllianceDeterrence

/-- Three strategic actors: aggressor (`challenger`), protégé (`target`), and guarantor (`ally`). -/
inductive Player where
  | challenger
  | target
  | ally
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.challenger, .target, .ally}
  complete i := by cases i <;> simp

/-- Four public states: `peace` (status quo), `attack` (crisis response), and two absorbing
outcomes (`defended` and `conquered`). -/
inductive State where
  | peace
  | attack
  | defended
  | conquered
  deriving DecidableEq, Repr

instance : Fintype State where
  elems := {.peace, .attack, .defended, .conquered}
  complete s := by cases s <;> simp

/-- State-dependent action type: `challenger` decides invasion at `peace`; `target` and `ally`
decide resistance/intervention at `attack`; absorbing states have `Unit`. -/
def Action : State → Player → Type
  | .peace, .challenger => Bool
  | .peace, .target => Unit
  | .peace, .ally => Unit
  | .attack, .challenger => Unit
  | .attack, .target => Bool
  | .attack, .ally => Bool
  | .defended, _ => Unit
  | .conquered, _ => Unit

instance (s : State) (i : Player) : Fintype (Action s i) := by
  cases s <;> cases i <;> dsimp [Action] <;> infer_instance

instance (s : State) (i : Player) : DecidableEq (Action s i) := by
  cases s <;> cases i <;> dsimp [Action] <;> infer_instance

instance (s : State) (i : Player) : Nonempty (Action s i) := by
  cases s <;> cases i
  · exact ⟨false⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨false⟩
  · exact ⟨false⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩

/-- Transition law of the 3-player extended-deterrence stochastic game. -/
def allianceTransition (s : State) (a : JointAction Action s) : FinDist State :=
  match s with
  | .peace => match a .challenger with | true => FinDist.pure .attack | false => FinDist.pure .peace
  | .attack =>
      match a .target, a .ally with
      | true, true => FinDist.pure .defended
      | _, _ => FinDist.pure .conquered
  | .defended => FinDist.pure .defended
  | .conquered => FinDist.pure .conquered

/-- Absorbing payoffs in `defended` and `conquered`. -/
def terminalPayoff (cA R : ℚ) (s : State) (i : Player) : ℚ :=
  match s, i with
  | .defended, .challenger => -1
  | .defended, .target => 1 / 2
  | .defended, .ally => -cA
  | .conquered, .challenger => 1
  | .conquered, .target => -1
  | .conquered, .ally => -R
  | _, _ => 0

/-- Exact rational stage payoffs parameterized by ally defense cost `cA` and alliance-reputation
stake `R`. -/
def alliancePayoff (cA R : ℚ) (s : State) (i : Player) (a : JointAction Action s) : ℚ :=
  match s with
  | .peace =>
      match a .challenger with
      | true => 0
      | false => match i with | .challenger => 0 | .target => 1 | .ally => 1
  | .attack =>
      match a .target, a .ally with
      | true, true => terminalPayoff cA R .defended i
      | true, false =>
          match i with
          | .challenger => 1
          | .target => -2
          | .ally => -R
      | false, _ => terminalPayoff cA R .conquered i
  | .defended => terminalPayoff cA R .defended i
  | .conquered => terminalPayoff cA R .conquered i

/-- Three-player extended-deterrence stochastic game instantiated as a `Game Action`. -/
def allianceGame (cA R : ℚ) : Game Action :=
  Game.ofRat (transition := allianceTransition) (payoff := alliancePayoff cA R)

/-- Concrete benchmark instance with defense cost `cA = 1/2`. -/
def allianceWitnessGame (R : ℚ) : Game Action :=
  allianceGame (1 / 2) R

/-- Normalized discounted subgame payoff from history `h` and state `s`. -/
def subgamePayoff (G : Game Action) (σ : Profile Action) (i : Player)
    (l : ℝ) (h : History Action) (s : State) : ℝ :=
  discounted (fun t => G.stage σ i t h s) l

/-- Subgame-perfect discounted equilibrium (SPE) over all states and histories, using UNIFORM's
unilateral-deviation relation (`deviation_iff`). -/
def IsSPE (G : Game Action) (l : ℝ) (σ : Profile Action) : Prop :=
  ∀ (h : History Action) (s : State) (i : Player) (τ : Profile Action),
    (∀ j, j ≠ i → τ j = σ j) →
    subgamePayoff G τ i l h s ≤ subgamePayoff G σ i l h s

/-- Equivalence between `IsSPE` and `Function.update σ i ρ` via `deviation_iff`. -/
theorem isSPE_iff_update (G : Game Action) (l : ℝ) (σ : Profile Action) :
    IsSPE G l σ ↔
      ∀ (h : History Action) (s : State) (i : Player) (ρ : Strategy Action i),
        subgamePayoff G (Function.update σ i ρ) i l h s ≤ subgamePayoff G σ i l h s := by
  constructor
  · intro hSPE h s i ρ
    exact hSPE h s i (Function.update σ i ρ)
      ((deviation_iff σ (Function.update σ i ρ) i).mpr ⟨ρ, rfl⟩)
  · intro hUpd h s i τ hdev
    obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
    exact hUpd h s i ρ

/-! ## Strategy Profiles: NATO Deterrence vs Cheap-Talk Collapse -/

/-- Stationary 3-player profile given `(invade, resist, defend) : Bool × Bool × Bool`. -/
def stationaryAllianceProfile (invade resist defend : Bool) : Profile Action
  | .challenger => fun _ s =>
      match s with
      | .peace => FinDist.pure invade
      | .attack => FinDist.pure ()
      | .defended => FinDist.pure ()
      | .conquered => FinDist.pure ()
  | .target => fun _ s =>
      match s with
      | .peace => FinDist.pure ()
      | .attack => FinDist.pure resist
      | .defended => FinDist.pure ()
      | .conquered => FinDist.pure ()
  | .ally => fun _ s =>
      match s with
      | .peace => FinDist.pure ()
      | .attack => FinDist.pure defend
      | .defended => FinDist.pure ()
      | .conquered => FinDist.pure ()

/-- `stationaryAllianceProfile` is invariant across histories with equal `h.length % 2`. -/
theorem stationaryAllianceProfile_phase_invariant (invade resist defend : Bool) (i : Player)
    {h₁ h₂ : History Action} (_hlen : h₁.length % 2 = h₂.length % 2) (s : State) :
    stationaryAllianceProfile invade resist defend i h₁ s =
      stationaryAllianceProfile invade resist defend i h₂ s := by
  cases i <;> cases s <;> rfl

/-- NATO extended-deterrence profile: Challenger holds, Target resists, Ally honors defense. -/
def natoProfile : Profile Action :=
  stationaryAllianceProfile false true true

/-- Cheap-talk collapse profile: Challenger invades, Target yields, Ally abandons. -/
def cheapTalkCollapseProfile : Profile Action :=
  stationaryAllianceProfile true false false

/-- Ally unilateral abandonment strategy at `attack`. -/
def abandonStrategy : Strategy Action .ally :=
  fun _ s =>
    match s with
    | .peace => FinDist.pure ()
    | .attack => FinDist.pure false
    | .defended => FinDist.pure ()
    | .conquered => FinDist.pure ()

/-- Phase profile wrapper (trivial `Unit` phase) for `stationaryAllianceProfile`. -/
def alliancePhaseProfile (invade resist defend : Bool) : Game.PhaseProfile Action Unit :=
  fun i s _ => stationaryAllianceProfile invade resist defend i [] s

lemma allianceProfile_opponentsFactor (invade resist defend : Bool) (i : Player) :
    Game.OpponentsFactorThroughPhase (stationaryAllianceProfile invade resist defend) i
      (fun _ => ()) ((alliancePhaseProfile invade resist defend).opponents i) := by
  intro j _ h s
  cases j <;> cases s <;> rfl

/-! ## Absorbing States, Subgame Payoffs, and History-Shift Helper -/

lemma stage_defended_const (cA R : ℚ) (σ : Profile Action) (i : Player)
    (t : ℕ) (h : History Action) :
    (allianceGame cA R).stage σ i t h .defended = (terminalPayoff cA R .defended i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction Action .defended,
        ((allianceGame cA R).stageGame .defended).payoff i a =
          (terminalPayoff cA R .defended i : ℝ) := fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction Action .defended,
        ((allianceGame cA R).transition .defended a).expect
            (fun s' => (allianceGame cA R).stage σ i n (⟨.defended, a⟩ :: h) s') =
          (terminalPayoff cA R .defended i : ℝ) := by
      intro a
      change (FinDist.pure State.defended).expect _ = _
      rw [FinDist.expect_pure]
      exact ih _
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

lemma stage_conquered_const (cA R : ℚ) (σ : Profile Action) (i : Player)
    (t : ℕ) (h : History Action) :
    (allianceGame cA R).stage σ i t h .conquered = (terminalPayoff cA R .conquered i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction Action .conquered,
        ((allianceGame cA R).stageGame .conquered).payoff i a =
          (terminalPayoff cA R .conquered i : ℝ) := fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction Action .conquered,
        ((allianceGame cA R).transition .conquered a).expect
            (fun s' => (allianceGame cA R).stage σ i n (⟨.conquered, a⟩ :: h) s') =
          (terminalPayoff cA R .conquered i : ℝ) := by
      intro a
      change (FinDist.pure State.conquered).expect _ = _
      rw [FinDist.expect_pure]
      exact ih _
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-- Shifting a strategy by a fixed prefix history `h₀` translates any subgame deviation at `(h₀, s)`
to an empty-history deviation at `([], s)`, allowing direct reuse of
`Game.discounted_le_of_bellman_superharmonic` at arbitrary histories `h₀`. -/
def shiftStrategy {i : Player} (h₀ : History Action) (ρ : Strategy Action i) :
    Strategy Action i :=
  fun h s => ρ (h ++ h₀) s

lemma stage_update_stationary_shift (G : Game Action) (invade resist defend : Bool)
    (i : Player) (ρ : Strategy Action i) (h₀ : History Action) :
    ∀ (t : ℕ) (h : History Action) (s : State),
      G.stage (Function.update (stationaryAllianceProfile invade resist defend) i ρ) i t
          (h ++ h₀) s =
        G.stage (Function.update (stationaryAllianceProfile invade resist defend) i
          (shiftStrategy h₀ ρ)) i t h s := by
  intro t
  induction t with
  | zero =>
    intro h s
    unfold Game.stage
    have hlaw : jointLaw (Function.update (stationaryAllianceProfile invade resist defend) i ρ)
          (h ++ h₀) s =
        jointLaw (Function.update (stationaryAllianceProfile invade resist defend) i
          (shiftStrategy h₀ ρ)) h s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp [shiftStrategy]
      · simp only [Function.update_of_ne hj]
        cases j <;> cases s <;> rfl
    rw [hlaw]
  | succ n ih =>
    intro h s
    rw [Game.stage_succ, Game.stage_succ]
    have hlaw : jointLaw (Function.update (stationaryAllianceProfile invade resist defend) i ρ)
          (h ++ h₀) s =
        jointLaw (Function.update (stationaryAllianceProfile invade resist defend) i
          (shiftStrategy h₀ ρ)) h s := by
      refine jointLaw_congr fun j => ?_
      by_cases hj : j = i
      · subst hj
        simp [shiftStrategy]
      · simp only [Function.update_of_ne hj]
        cases j <;> cases s <;> rfl
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => ?_
    refine FinDist.expect_congr _ fun s' => ?_
    simpa [List.cons_append] using ih (⟨s, a⟩ :: h) s'

lemma subgamePayoff_update_eq_stream_shift (G : Game Action) (invade resist defend : Bool)
    (i : Player) (ρ : Strategy Action i) (l : ℝ) (h₀ : History Action) (s : State) :
    subgamePayoff G (Function.update (stationaryAllianceProfile invade resist defend) i ρ)
        i l h₀ s =
      discounted (G.stream s (Function.update (stationaryAllianceProfile invade resist defend) i
        (shiftStrategy h₀ ρ)) i) l := by
  unfold subgamePayoff Game.stream
  congr 1
  funext t
  simpa using stage_update_stationary_shift G invade resist defend i ρ h₀ t [] s

lemma jointLaw_stationary_state (invade resist defend : Bool) (h : History Action) (s : State) :
    jointLaw (stationaryAllianceProfile invade resist defend) h s =
      FinDist.pure (fun j : Player =>
        match s, j with
        | .peace, .challenger => invade
        | .peace, .target => ()
        | .peace, .ally => ()
        | .attack, .challenger => ()
        | .attack, .target => resist
        | .attack, .ally => defend
        | .defended, _ => ()
        | .conquered, _ => ()) := by
  have hlaw : jointLaw (stationaryAllianceProfile invade resist defend) h s =
      FinDist.productD (fun j : Player =>
        FinDist.pure (match s, j with
          | .peace, .challenger => invade
          | .peace, .target => ()
          | .peace, .ally => ()
          | .attack, .challenger => ()
          | .attack, .target => resist
          | .attack, .ally => defend
          | .defended, _ => ()
          | .conquered, _ => ())) := by
    unfold jointLaw
    congr 1
    funext j
    cases s <;> cases j <;> rfl
  rw [hlaw, FinDist.productD_pure]

lemma mdpJointLaw_alliance (invade resist defend : Bool) (i : Player) (s : State)
    (a : Action s i) :
    Game.mdpJointLaw ((alliancePhaseProfile invade resist defend).opponents i) s () a =
      FinDist.pure (fun j : Player =>
        if hj : j = i then hj ▸ a
        else match s, j with
          | .peace, .challenger => invade
          | .peace, .target => ()
          | .peace, .ally => ()
          | .attack, .challenger => ()
          | .attack, .target => resist
          | .attack, .ally => defend
          | .defended, _ => ()
          | .conquered, _ => ()) := by
  have h : Game.mdpJointLaw ((alliancePhaseProfile invade resist defend).opponents i) s () a =
      FinDist.productD (fun j : Player =>
        FinDist.pure (if hj : j = i then hj ▸ a
          else match s, j with
            | .peace, .challenger => invade
            | .peace, .target => ()
            | .peace, .ally => ()
            | .attack, .challenger => ()
            | .attack, .target => resist
            | .attack, .ally => defend
            | .defended, _ => ()
            | .conquered, _ => ())) := by
    unfold Game.mdpJointLaw
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      ext x
      simp [FinDist.pure]
    · simp only [hj, ↓reduceDIte]
      cases s <;> cases j <;>
        (ext x; simp [Game.PhaseProfile.opponents, alliancePhaseProfile,
          stationaryAllianceProfile, FinDist.pure])
  rw [h, FinDist.productD_pure]

/-! ## Exact Subgame Payoffs under `natoProfile` and `cheapTalkCollapseProfile` -/

/-- Exact subgame value table for `natoProfile` at every state `s` and player `i`. -/
def natoValue (cA R : ℚ) (s : State) (i : Player) : ℝ :=
  match s, i with
  | .peace, .challenger => 0
  | .peace, .target => 1
  | .peace, .ally => 1
  | .attack, _ => (terminalPayoff cA R .defended i : ℝ)
  | .defended, _ => (terminalPayoff cA R .defended i : ℝ)
  | .conquered, _ => (terminalPayoff cA R .conquered i : ℝ)

lemma natoProfile_stage_eq (cA R : ℚ) (i : Player) (t : ℕ) (h : History Action) (s : State) :
    (allianceGame cA R).stage natoProfile i t h s = natoValue cA R s i := by
  induction t generalizing h s with
  | zero =>
    unfold Game.stage
    rw [natoProfile, jointLaw_stationary_state, FinDist.expect_pure]
    cases s <;> cases i <;>
      simp [allianceGame, Game.ofRat, alliancePayoff, terminalPayoff, natoValue]
  | succ n ih =>
    cases s with
    | peace =>
      rw [Game.stage_succ, natoProfile, jointLaw_stationary_state, FinDist.expect_pure]
      have htr : (allianceGame cA R).transition .peace
          (fun j : Player => match j with
            | .challenger => (false : Action .peace .challenger)
            | .target => ()
            | .ally => ()) = FinDist.pure .peace := rfl
      change ((allianceGame cA R).transition .peace
          (fun j : Player => match j with
            | .challenger => (false : Action .peace .challenger)
            | .target => ()
            | .ally => ())).expect _ = _
      rw [htr, FinDist.expect_pure]
      exact ih _ .peace
    | attack =>
      rw [Game.stage_succ, natoProfile, jointLaw_stationary_state, FinDist.expect_pure]
      have htr : (allianceGame cA R).transition .attack
          (fun j : Player => match j with
            | .challenger => ()
            | .target => (true : Action .attack .target)
            | .ally => (true : Action .attack .ally)) = FinDist.pure .defended := rfl
      change ((allianceGame cA R).transition .attack
          (fun j : Player => match j with
            | .challenger => ()
            | .target => (true : Action .attack .target)
            | .ally => (true : Action .attack .ally))).expect _ = _
      rw [htr, FinDist.expect_pure]
      rw [stage_defended_const]
      cases i <;> rfl
    | defended =>
      rw [stage_defended_const]
      cases i <;> rfl
    | conquered =>
      rw [stage_conquered_const]
      cases i <;> rfl

/-- Exact discounted subgame payoff of `natoProfile` at any history `h` and state `s`. -/
theorem natoProfile_subgamePayoff (cA R : ℚ) (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : History Action) (s : State) :
    subgamePayoff (allianceGame cA R) natoProfile i l h s = natoValue cA R s i := by
  unfold subgamePayoff
  have hfn : (fun t => (allianceGame cA R).stage natoProfile i t h s) =
      fun _ => natoValue cA R s i := funext fun t => natoProfile_stage_eq cA R i t h s
  rw [hfn]
  exact discounted_const _ l hl0 hl1

/-- Ally's unilateral deviation to `abandonStrategy` at `(h, attack)` against `natoProfile`
yields exact discounted payoff `-R`. -/
theorem ally_abandon_subgamePayoff (cA R : ℚ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : History Action) :
    subgamePayoff (allianceGame cA R) (Function.update natoProfile .ally abandonStrategy)
        .ally l h .attack = -(R : ℝ) := by
  have hlaw : jointLaw (Function.update natoProfile .ally abandonStrategy) h .attack =
      FinDist.pure (fun j : Player =>
        match j with | .challenger => () | .target => true | .ally => false) := by
    have hprod : jointLaw (Function.update natoProfile .ally abandonStrategy) h .attack =
        FinDist.productD (fun j : Player =>
          FinDist.pure (match j with | .challenger => () | .target => true | .ally => false)) := by
      unfold jointLaw
      congr 1
      funext j
      cases j <;> rfl
    rw [hprod, FinDist.productD_pure]
  have hst : ∀ t : ℕ,
      (allianceGame cA R).stage (Function.update natoProfile .ally abandonStrategy)
          .ally t h .attack = -(R : ℝ) := by
    intro t
    cases t with
    | zero =>
      unfold Game.stage
      rw [hlaw, FinDist.expect_pure]
      simp [allianceGame, Game.ofRat, alliancePayoff]
    | succ n =>
      rw [Game.stage_succ, hlaw, FinDist.expect_pure]
      have htr : (allianceGame cA R).transition .attack
          (fun j : Player => match j with
            | .challenger => () | .target => true | .ally => false) =
          FinDist.pure .conquered := by
        simp [allianceGame, Game.ofRat, allianceTransition]
      rw [htr, FinDist.expect_pure, stage_conquered_const]
      simp [terminalPayoff]
  unfold subgamePayoff
  rw [funext hst]
  exact discounted_const _ l hl0 hl1

/-- Bellman superharmonicity of `natoValue` for all three players whenever `cA ≤ R`. -/
theorem natoValue_bellman_superharmonic (cA R : ℚ) (hCred : cA ≤ R)
    (i : Player) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (x : State × Unit) :
    l * StochasticBellman.bellman
        ((allianceGame cA R).onePlayerMDP i id ((alliancePhaseProfile false true true).opponents i))
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * natoValue cA R y.1 i) x ≤
      natoValue cA R x.1 i := by
  classical
  have hCredR : (cA : ℝ) ≤ (R : ℝ) := Rat.cast_le.mpr hCred
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ hl0 hl1]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le (((allianceGame cA R).onePlayerMDP i id _).available x) _ fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore _ l _ (s, ()) (⟨s, a⟩ : Σ s', Action s' i) ≤ _
  unfold StochasticBellman.normalizedScore
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  rw [mdpJointLaw_alliance, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_map]
  cases s with
  | peace =>
    cases i with
    | challenger =>
      cases a <;>
        (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
           FinDist.expect_pure, natoValue, terminalPayoff, ↓reduceDIte]
         push_cast
         linarith)
    | target =>
      simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
        FinDist.expect_pure, natoValue, show Player.challenger ≠ Player.target by decide,
        ↓reduceDIte]
      push_cast
      linarith
    | ally =>
      simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
        FinDist.expect_pure, natoValue, show Player.challenger ≠ Player.ally by decide,
        ↓reduceDIte]
      push_cast
      linarith
  | attack =>
    cases i with
    | challenger =>
      simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
        FinDist.expect_pure, natoValue, terminalPayoff,
        show Player.target ≠ Player.challenger by decide,
        show Player.ally ≠ Player.challenger by decide, ↓reduceDIte]
      push_cast
      linarith
    | target =>
      cases a <;>
        (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
           FinDist.expect_pure, natoValue, terminalPayoff,
           show Player.ally ≠ Player.target by decide, ↓reduceDIte]
         push_cast
         linarith)
    | ally =>
      cases a <;>
        (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
           FinDist.expect_pure, natoValue, terminalPayoff,
           show Player.target ≠ Player.ally by decide, ↓reduceDIte]
         push_cast
         linarith)
  | defended =>
    cases i <;>
      (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
         FinDist.expect_pure, natoValue, terminalPayoff]
       push_cast
       linarith)
  | conquered =>
    cases i <;>
      (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
         FinDist.expect_pure, natoValue, terminalPayoff]
       push_cast
       linarith)

/-- **General 3-Player NATO Extended-Deterrence Credibility Theorem:**
For any defense cost `cA`, alliance-reputation stake `R`, and discount weight `l ∈ (0, 1)`,
`natoProfile = (Hold, Resist, Defend)` is a subgame-perfect discounted equilibrium over *all*
arbitrary history-dependent behavioral strategies **if and only if** `cA ≤ R`. -/
theorem nato_credible_iff (cA R : ℚ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsSPE (allianceGame cA R) l natoProfile ↔ cA ≤ R := by
  rw [isSPE_iff_update]
  constructor
  · intro hSPE
    have hdev := hSPE [] .attack .ally abandonStrategy
    rw [ally_abandon_subgamePayoff cA R hl0 hl1 [],
      natoProfile_subgamePayoff cA R .ally hl0 hl1 [] .attack] at hdev
    simp only [natoValue, terminalPayoff] at hdev
    have hr : (cA : ℝ) ≤ (R : ℝ) := by push_cast at hdev; linarith
    exact Rat.cast_le.mp hr
  · intro hCred h s i ρ
    rw [natoProfile_subgamePayoff cA R i hl0 hl1 h s, natoProfile,
      subgamePayoff_update_eq_stream_shift (allianceGame cA R) false true true i ρ l h s]
    exact (allianceGame cA R).discounted_le_of_bellman_superharmonic
      (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
      (allianceProfile_opponentsFactor false true true i)
      (shiftStrategy h ρ) hl0 (le_of_lt hl1)
      (natoValue_bellman_superharmonic cA R hCred i hl0 (le_of_lt hl1)) s

/-! ## Cheap-Talk Collapse SPE when `R ≤ cA` -/

/-- Exact subgame value table for `cheapTalkCollapseProfile = (Invade, Yield, Abandon)`. -/
def collapseValue (cA R : ℚ) (l : ℝ) (s : State) (i : Player) : ℝ :=
  match s with
  | .peace => (1 - l) * (terminalPayoff cA R .conquered i : ℝ)
  | .attack => (terminalPayoff cA R .conquered i : ℝ)
  | .defended => (terminalPayoff cA R .defended i : ℝ)
  | .conquered => (terminalPayoff cA R .conquered i : ℝ)

lemma collapse_stage_eq (cA R : ℚ) (i : Player) (t : ℕ) (h : History Action) (s : State) :
    (allianceGame cA R).stage cheapTalkCollapseProfile i t h s =
      match s, t with
      | .peace, 0 => 0
      | .peace, _ + 1 => (terminalPayoff cA R .conquered i : ℝ)
      | .attack, _ => (terminalPayoff cA R .conquered i : ℝ)
      | .defended, _ => (terminalPayoff cA R .defended i : ℝ)
      | .conquered, _ => (terminalPayoff cA R .conquered i : ℝ) := by
  cases s with
  | peace =>
    cases t with
    | zero =>
      unfold Game.stage
      rw [cheapTalkCollapseProfile, jointLaw_stationary_state, FinDist.expect_pure]
      simp [allianceGame, Game.ofRat, alliancePayoff]
    | succ n =>
      rw [Game.stage_succ, cheapTalkCollapseProfile, jointLaw_stationary_state, FinDist.expect_pure]
      have htr : (allianceGame cA R).transition .peace
          (fun j : Player => match j with
            | .challenger => (true : Action .peace .challenger)
            | .target => ()
            | .ally => ()) = FinDist.pure .attack := rfl
      change ((allianceGame cA R).transition .peace
          (fun j : Player => match j with
            | .challenger => (true : Action .peace .challenger)
            | .target => ()
            | .ally => ())).expect _ = _
      rw [htr, FinDist.expect_pure]
      cases n with
      | zero =>
        unfold Game.stage
        rw [jointLaw_stationary_state, FinDist.expect_pure]
        simp [allianceGame, Game.ofRat, alliancePayoff]
      | succ m =>
        rw [Game.stage_succ, jointLaw_stationary_state, FinDist.expect_pure]
        have htr2 : (allianceGame cA R).transition .attack
            (fun j : Player => match j with
              | .challenger => ()
              | .target => (false : Action .attack .target)
              | .ally => (false : Action .attack .ally)) = FinDist.pure .conquered := rfl
        change ((allianceGame cA R).transition .attack
            (fun j : Player => match j with
              | .challenger => ()
              | .target => (false : Action .attack .target)
              | .ally => (false : Action .attack .ally))).expect _ = _
        rw [htr2, FinDist.expect_pure, stage_conquered_const]
  | attack =>
    cases t with
    | zero =>
      unfold Game.stage
      rw [cheapTalkCollapseProfile, jointLaw_stationary_state, FinDist.expect_pure]
      simp [allianceGame, Game.ofRat, alliancePayoff]
    | succ n =>
      rw [Game.stage_succ, cheapTalkCollapseProfile, jointLaw_stationary_state, FinDist.expect_pure]
      have htr : (allianceGame cA R).transition .attack
          (fun j : Player => match j with
            | .challenger => ()
            | .target => (false : Action .attack .target)
            | .ally => (false : Action .attack .ally)) = FinDist.pure .conquered := rfl
      change ((allianceGame cA R).transition .attack
          (fun j : Player => match j with
            | .challenger => ()
            | .target => (false : Action .attack .target)
            | .ally => (false : Action .attack .ally))).expect _ = _
      rw [htr, FinDist.expect_pure, stage_conquered_const]
  | defended => exact stage_defended_const cA R _ i t h
  | conquered => exact stage_conquered_const cA R _ i t h

/-- Exact discounted subgame payoff of `cheapTalkCollapseProfile`. -/
theorem collapseProfile_subgamePayoff (cA R : ℚ) (i : Player) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (h : History Action) (s : State) :
    subgamePayoff (allianceGame cA R) cheapTalkCollapseProfile i l h s =
      collapseValue cA R l s i := by
  unfold subgamePayoff
  cases s with
  | peace =>
    rw [StochasticBellman.discounted_eq_one_step
      (B := (allianceGame cA R).payoffBound)
      (fun t => (allianceGame cA R).abs_stage_le_payoffBound _ i t h .peace)
      hl0 (le_of_lt hl1)]
    have h0 : (allianceGame cA R).stage cheapTalkCollapseProfile i 0 h .peace = 0 :=
      collapse_stage_eq cA R i 0 h .peace
    have htail : tail (fun t => (allianceGame cA R).stage cheapTalkCollapseProfile i t h .peace) =
        fun _ => (terminalPayoff cA R .conquered i : ℝ) :=
      funext fun t => collapse_stage_eq cA R i (t + 1) h .peace
    rw [h0, htail, discounted_const _ l hl0 hl1]
    simp [collapseValue]
  | attack =>
    have hfn : (fun t => (allianceGame cA R).stage cheapTalkCollapseProfile i t h .attack) =
        fun _ => (terminalPayoff cA R .conquered i : ℝ) :=
      funext fun t => collapse_stage_eq cA R i t h .attack
    rw [hfn, discounted_const _ l hl0 hl1]
    rfl
  | defended =>
    have hfn : (fun t => (allianceGame cA R).stage cheapTalkCollapseProfile i t h .defended) =
        fun _ => (terminalPayoff cA R .defended i : ℝ) :=
      funext fun t => collapse_stage_eq cA R i t h .defended
    rw [hfn, discounted_const _ l hl0 hl1]
    rfl
  | conquered =>
    have hfn : (fun t => (allianceGame cA R).stage cheapTalkCollapseProfile i t h .conquered) =
        fun _ => (terminalPayoff cA R .conquered i : ℝ) :=
      funext fun t => collapse_stage_eq cA R i t h .conquered
    rw [hfn, discounted_const _ l hl0 hl1]
    rfl

/-- Bellman superharmonicity of `collapseValue`: `cheapTalkCollapseProfile` is always an SPE
(for every `l ∈ (0, 1)`), capturing the collapse of deterrence when ally defense is cheap talk. -/
theorem collapseValue_bellman_superharmonic (cA R : ℚ) (i : Player)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (x : State × Unit) :
    l * StochasticBellman.bellman
        ((allianceGame cA R).onePlayerMDP i id
          ((alliancePhaseProfile true false false).opponents i))
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * collapseValue cA R l y.1 i) x ≤
      collapseValue cA R l x.1 i := by
  classical
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ hl0 hl1]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le (((allianceGame cA R).onePlayerMDP i id _).available x) _ fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore _ l _ (s, ()) (⟨s, a⟩ : Σ s', Action s' i) ≤ _
  unfold StochasticBellman.normalizedScore
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  rw [mdpJointLaw_alliance, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_map]
  cases s with
  | peace =>
    cases i with
    | challenger =>
      cases a <;>
        (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
           FinDist.expect_pure, collapseValue, terminalPayoff, ↓reduceDIte]
         push_cast
         nlinarith)
    | target =>
      simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
        FinDist.expect_pure, collapseValue, terminalPayoff,
        show Player.challenger ≠ Player.target by decide, ↓reduceDIte]
      push_cast
      linarith
    | ally =>
      simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
        FinDist.expect_pure, collapseValue, terminalPayoff,
        show Player.challenger ≠ Player.ally by decide, ↓reduceDIte]
      push_cast
      linarith
  | attack =>
    cases i with
    | challenger =>
      simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
        FinDist.expect_pure, collapseValue, terminalPayoff,
        show Player.target ≠ Player.challenger by decide,
        show Player.ally ≠ Player.challenger by decide, ↓reduceDIte]
      push_cast
      linarith
    | target =>
      cases a <;>
        (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
           FinDist.expect_pure, collapseValue, terminalPayoff,
           show Player.ally ≠ Player.target by decide, ↓reduceDIte]
         push_cast
         linarith)
    | ally =>
      cases a <;>
        (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
           FinDist.expect_pure, collapseValue, terminalPayoff,
           show Player.target ≠ Player.ally by decide, ↓reduceDIte]
         push_cast
         linarith)
  | defended =>
    cases i <;>
      (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
         FinDist.expect_pure, collapseValue, terminalPayoff]
       push_cast
       linarith)
  | conquered =>
    cases i <;>
      (simp only [allianceGame, Game.ofRat, alliancePayoff, allianceTransition,
         FinDist.expect_pure, collapseValue, terminalPayoff]
       push_cast
       linarith)

/-- `cheapTalkCollapseProfile` is a subgame-perfect equilibrium for every `l ∈ (0, 1)`. -/
theorem cheapTalkCollapseProfile_isSPE (cA R : ℚ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    IsSPE (allianceGame cA R) l cheapTalkCollapseProfile := by
  rw [isSPE_iff_update]
  intro h s i ρ
  rw [collapseProfile_subgamePayoff cA R i hl0 hl1 h s, cheapTalkCollapseProfile,
    subgamePayoff_update_eq_stream_shift (allianceGame cA R) true false false i ρ l h s]
  exact (allianceGame cA R).discounted_le_of_bellman_superharmonic
    (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
    (allianceProfile_opponentsFactor true false false i)
    (shiftStrategy h ρ) hl0 (le_of_lt hl1)
    (collapseValue_bellman_superharmonic cA R i hl0 (le_of_lt hl1)) s

/-! ## Concrete Rational Witnesses (`cA = 1/2`, `l = 1/4`, `R* = 1/2`) -/

/-- Exact credibility threshold at `cA = 1/2`, `l = 1/4`: NATO deterrence is SPE iff `1/2 ≤ R`. -/
theorem witness_nato_threshold_iff (R : ℚ) :
    IsSPE (allianceWitnessGame R) (1 / 4) natoProfile ↔ (1 / 2 : ℚ) ≤ R :=
  nato_credible_iff (1 / 2) R (by norm_num) (by norm_num)

/-- **Headline 3-Player Alliance Deterrence Witness Theorem (`cA = 1/2`, `l = 1/4`, `β = 3/4`):**
1. At `R = 3/4 ≥ 1/2`: `natoProfile` IS an SPE with on-path payoffs `(0, 1, 1)` (credible NATO
   extended deterrence).
2. At `R = 1/4 < 1/2`: `natoProfile` is NOT an SPE (ally gains `+1/4` from abandoning at `attack`:
   `-1/4 > -1/2`), whereas `cheapTalkCollapseProfile` IS an SPE yielding conquest payoffs
   `(3/4, -3/4, -3/16)`. -/
theorem witness_alliance_deterrence :
    IsSPE (allianceWitnessGame (3 / 4)) (1 / 4) natoProfile ∧
    subgamePayoff (allianceWitnessGame (3 / 4)) natoProfile .challenger (1 / 4) [] .peace = 0 ∧
    subgamePayoff (allianceWitnessGame (3 / 4)) natoProfile .target (1 / 4) [] .peace = 1 ∧
    subgamePayoff (allianceWitnessGame (3 / 4)) natoProfile .ally (1 / 4) [] .peace = 1 ∧
    ¬ IsSPE (allianceWitnessGame (1 / 4)) (1 / 4) natoProfile ∧
    IsSPE (allianceWitnessGame (1 / 4)) (1 / 4) cheapTalkCollapseProfile ∧
    subgamePayoff (allianceWitnessGame (1 / 4)) cheapTalkCollapseProfile .challenger
      (1 / 4) [] .peace = 3 / 4 ∧
    subgamePayoff (allianceWitnessGame (1 / 4)) cheapTalkCollapseProfile .target
      (1 / 4) [] .peace = -(3 / 4) ∧
    subgamePayoff (allianceWitnessGame (1 / 4)) cheapTalkCollapseProfile .ally
      (1 / 4) [] .peace = -(3 / 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (witness_nato_threshold_iff (3 / 4)).mpr (by norm_num)
  · exact natoProfile_subgamePayoff (1 / 2) (3 / 4) .challenger (by norm_num) (by norm_num) []
      .peace
  · exact natoProfile_subgamePayoff (1 / 2) (3 / 4) .target (by norm_num) (by norm_num) [] .peace
  · exact natoProfile_subgamePayoff (1 / 2) (3 / 4) .ally (by norm_num) (by norm_num) [] .peace
  · rw [witness_nato_threshold_iff (1 / 4)]
    norm_num
  · exact cheapTalkCollapseProfile_isSPE (1 / 2) (1 / 4) (by norm_num) (by norm_num)
  · rw [allianceWitnessGame, collapseProfile_subgamePayoff (1 / 2) (1 / 4) .challenger
      (by norm_num) (by norm_num) [] .peace]
    norm_num [collapseValue, terminalPayoff]
  · rw [allianceWitnessGame, collapseProfile_subgamePayoff (1 / 2) (1 / 4) .target
      (by norm_num) (by norm_num) [] .peace]
    norm_num [collapseValue, terminalPayoff]
  · rw [allianceWitnessGame, collapseProfile_subgamePayoff (1 / 2) (1 / 4) .ally
      (by norm_num) (by norm_num) [] .peace]
    norm_num [collapseValue, terminalPayoff]

end Uniform.Examples.AllianceDeterrence
