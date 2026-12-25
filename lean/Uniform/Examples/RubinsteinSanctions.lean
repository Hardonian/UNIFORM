/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
public import Uniform.MathEconLib991Core
public import Uniform.MathEconLib991UG2Bridge
public import Mathlib.Data.Fin.VecNotation

/-!
# Rubinstein (1982) Alternating-Offers Bargaining with Trade Sanctions (Outside Options)

This module formalizes alternating-offers bargaining with an outside option (trade sanctions /
autarky fallback), following Ariel Rubinstein (1982), *Perfect Equilibrium in a Bargaining Model*,
Econometrica 50(1), pp. 97--109, and Binmore, Shaked & Sutton (1989), *An Outside Option
Experiment*, QJE 104(4), directly inside UNIFORM's `Uniform.MathEconLib991.Game` and
`StochasticBellman.Model` engine.

## Model and Main Results

Two states (`proposerA`, `responderB`) bargain over a unit surplus `1` with common continuation
discount factor `δ = betaOfLambda l = 1 - l ∈ (0, 1)` (first-stage weight `l ∈ (0, 1)`):

* In `turnA`, `proposerA` proposes a division `offers k` (keeping `offers k`, giving
  `1 - offers k` to `responderB`); `responderB` responds with `accept` (absorbs into `agreed k`),
  `reject` (flow `(0, 0)`, shifts turn to `turnB`), or `optOut` (triggers trade sanctions,
  absorbing permanently into `sanctions` with payoffs `(wA, wB)`).
* In `turnB`, `responderB` proposes `offers k` (giving `offers k` to `proposerA`, keeping
  `1 - offers k`); `proposerA` responds with `true` (accept -> `agreed k`) or `false` (reject ->
  flow `(0, 0)`, shifts turn back to `turnA`).

We prove:
1. **Shaked--Sutton Contraction Uniqueness (`rubinstein_unique_spe_split`):** Any SPE payoff
   intervals `[mA, MA]` at `turnA` and `[mB, MB]` at `turnB` satisfying the Rubinstein
   outside-option bounds collapse to the unique point
   `V_A* = 1 - max (δ / (1 + δ)) wB`, `V_B* = 1 - δ * V_A*`.
2. **Exact Outside-Option Binding Threshold (`outside_option_binds_iff`):** Trade sanctions
   strictly shift the equilibrium split below Rubinstein's `1 / (1 + δ)` **iff**
   `δ / (1 + δ) < wB` (the Outside-Option Principle).
3. **Full Stochastic-Game Bellman Verification (`witness_rubinstein_sanctions`):** At exact
   rational witness `l = 1/3` (`δ = 2/3`), offer menu `{1/3, 2/5, 1/2, 3/5}`:
   * Binding threshold: `wB* = 2/5`.
   * Non-binding sanctions (`wB = 1/3 ≤ 2/5`): unique SPE split at `turnA` remains `(3/5, 2/5)`
     (and `(2/5, 3/5)` at `turnB`), verified as a full discounted Nash equilibrium over *all*
     arbitrary history-dependent behavioral strategies via
     `Game.discounted_le_of_bellman_superharmonic`.
   * Binding sanctions (`wB = 1/2 > 2/5`): unique SPE split shifts to `(1/2, 1/2)` at `turnA`
     (and `(1/3, 2/3)` at `turnB`), also verified over all history-dependent strategies via
     Bellman superharmonicity.
-/

@[expose] public noncomputable section

open Finset Uniform.MathEconLib991

namespace Uniform.Examples.RubinsteinSanctions

/-- The two bargaining states: Country A (first proposer) and Country B (holder of the
sanctions outside option). -/
inductive Player where
  | proposerA
  | responderB
  deriving DecidableEq, Repr

instance : Fintype Player where
  elems := {.proposerA, .responderB}
  complete i := by cases i <;> simp

/-- Country B's three possible responses to an offer at `turnA`. -/
inductive Resp where
  | accept
  | reject
  | optOut
  deriving DecidableEq, Repr

instance : Fintype Resp where
  elems := {.accept, .reject, .optOut}
  complete r := by cases r <;> simp

/-- Public bargaining states for a finite menu of `m` splits: alternating turns (`turnA`, `turnB`),
absorbing agreements (`agreed k`), and absorbing trade-sanctions breakdown (`sanctions`). -/
inductive State (m : ℕ) where
  | turnA
  | turnB
  | agreed (k : Fin m)
  | sanctions
  deriving DecidableEq, Repr

instance (m : ℕ) : Fintype (State m) where
  elems :=
    insert State.turnA (insert State.turnB (insert State.sanctions
      (Finset.univ.image State.agreed)))
  complete s := by
    cases s with
    | turnA => simp
    | turnB => simp
    | sanctions => simp
    | agreed k => simp

/-- State-dependent action type for alternating-offers bargaining over menu size `m`. -/
def Action (m : ℕ) : State m → Player → Type
  | .turnA, .proposerA => Fin m
  | .turnA, .responderB => Fin m → Resp
  | .turnB, .proposerA => Fin m → Bool
  | .turnB, .responderB => Fin m
  | .agreed _, _ => Unit
  | .sanctions, _ => Unit

instance (m : ℕ) (s : State m) (i : Player) : Fintype (Action m s i) := by
  cases s <;> cases i <;> dsimp [Action] <;> infer_instance

instance (m : ℕ) (s : State m) (i : Player) : DecidableEq (Action m s i) := by
  cases s <;> cases i <;> dsimp [Action] <;> infer_instance

instance (m : ℕ) [NeZero m] (s : State m) (i : Player) : Nonempty (Action m s i) := by
  cases s <;> cases i
  · exact ⟨(0 : Fin m)⟩
  · exact ⟨fun _ => .reject⟩
  · exact ⟨fun _ => false⟩
  · exact ⟨(0 : Fin m)⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩
  · exact ⟨()⟩

/-- Payoff to player `i` under agreed split `x` (`proposerA` gets `x`, `responderB` gets `1 - x`).
-/
def splitPayoff (x : ℚ) : Player → ℚ
  | .proposerA => x
  | .responderB => 1 - x

/-- Payoff to player `i` under absorbing trade sanctions `(wA, wB)`. -/
def sanctionsPayoff (wA wB : ℚ) : Player → ℚ
  | .proposerA => wA
  | .responderB => wB

/-- Transition kernel of the alternating-offers trade-sanctions bargaining game. -/
def rubinsteinTransition (m : ℕ) (s : State m) (a : JointAction (Action m) s) :
    FinDist (State m) :=
  match s with
  | .turnA =>
      match a .responderB (a .proposerA) with
      | .accept => FinDist.pure (.agreed (a .proposerA))
      | .reject => FinDist.pure .turnB
      | .optOut => FinDist.pure .sanctions
  | .turnB =>
      if a .proposerA (a .responderB) then
        FinDist.pure (.agreed (a .responderB))
      else
        FinDist.pure .turnA
  | .agreed k => FinDist.pure (.agreed k)
  | .sanctions => FinDist.pure .sanctions

/-- Exact rational stage payoffs of the alternating-offers trade-sanctions game. -/
def rubinsteinPayoff {m : ℕ} (offers : Fin m → ℚ) (wA wB : ℚ)
    (s : State m) (i : Player) (a : JointAction (Action m) s) : ℚ :=
  match s with
  | .turnA =>
      match a .responderB (a .proposerA) with
      | .accept => splitPayoff (offers (a .proposerA)) i
      | .reject => 0
      | .optOut => sanctionsPayoff wA wB i
  | .turnB =>
      if a .proposerA (a .responderB) then
        splitPayoff (offers (a .responderB)) i
      else
        0
  | .agreed k => splitPayoff (offers k) i
  | .sanctions => sanctionsPayoff wA wB i

/-- The Rubinstein (1982) trade-sanctions bargaining game as a `Uniform.MathEconLib991.Game`. -/
def rubinsteinGame {m : ℕ} (offers : Fin m → ℚ) (wA wB : ℚ) : Game (Action m) :=
  Game.ofRat (transition := rubinsteinTransition m) (payoff := rubinsteinPayoff offers wA wB)

/-- Discounted Nash equilibrium at initial state `s` and first-stage weight `l`, expressed via
UNIFORM's unilateral-deviation condition (`deviation_iff`). -/
def IsDiscountedNash {m : ℕ} (G : Game (Action m)) (l : ℝ) (s : State m)
    (σ : Profile (Action m)) : Prop :=
  ∀ (i : Player) (τ : Profile (Action m)),
    (∀ j, j ≠ i → τ j = σ j) →
    discounted (G.stream s τ i) l ≤ discounted (G.stream s σ i) l

/-- Equivalence between `IsDiscountedNash` and `Function.update σ i ρ` via `deviation_iff`. -/
theorem isDiscountedNash_iff_update {m : ℕ} (G : Game (Action m)) (l : ℝ) (s : State m)
    (σ : Profile (Action m)) :
    IsDiscountedNash G l s σ ↔
      ∀ (i : Player) (ρ : Strategy (Action m) i),
        discounted (G.stream s (Function.update σ i ρ) i) l ≤
          discounted (G.stream s σ i) l := by
  constructor
  · intro h i ρ
    exact h i (Function.update σ i ρ) ((deviation_iff σ (Function.update σ i ρ) i).mpr ⟨ρ, rfl⟩)
  · intro h i τ hdev
    obtain ⟨ρ, rfl⟩ := (deviation_iff σ τ i).mp hdev
    exact h i ρ

/-! ## Part 1: Continuous-Offer Rubinstein + Outside-Option Uniqueness & Threshold -/

/-- Exact Rubinstein (1982) + Binmore--Shaked--Sutton (1989) unique SPE share for `proposerA`
at `turnA` under continuation factor `δ` and sanctions outside option `wB`. -/
def rubinsteinShareA (δ wB : ℝ) : ℝ :=
  1 - max (δ / (1 + δ)) wB

/-- Exact unique SPE share for `responderB` at `turnB`. -/
def rubinsteinShareB (δ wB : ℝ) : ℝ :=
  1 - δ * rubinsteinShareA δ wB

/-- **Shaked--Sutton Contraction Uniqueness Theorem (with Outside Option):**
For any continuation discount factor `δ ∈ (0, 1)` and any sanctions outside option `wB ∈ ℝ`,
any SPE payoff intervals `[mA, MA]` (for A at `turnA`) and `[mB, MB]` (for B at `turnB`)
satisfying the Rubinstein outside-option bounds collapse to the unique exact point
`(rubinsteinShareA δ wB, rubinsteinShareB δ wB)`. -/
theorem rubinstein_unique_spe_split {δ wB mA MA mB MB : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA_le : mA ≤ MA) (hB_le : mB ≤ MB)
    (hMA : MA ≤ 1 - max (δ * mB) wB) (hmA : 1 - max (δ * MB) wB ≤ mA)
    (hMB : MB ≤ 1 - δ * mA) (hmB : 1 - δ * MA ≤ mB) :
    mA = rubinsteinShareA δ wB ∧ MA = rubinsteinShareA δ wB ∧
    mB = rubinsteinShareB δ wB ∧ MB = rubinsteinShareB δ wB := by
  have hmax_lip : max (δ * MB) wB - max (δ * mB) wB ≤ δ * (MB - mB) := by
    have h1 : δ * mB ≤ max (δ * mB) wB := le_max_left _ _
    have h2 : wB ≤ max (δ * mB) wB := le_max_right _ _
    have h3 : max (δ * MB) wB ≤ max (δ * mB) wB + δ * (MB - mB) := by
      refine max_le ?_ ?_
      · linarith
      · have : 0 ≤ δ * (MB - mB) := mul_nonneg (le_of_lt hδ0) (by linarith)
        linarith
    linarith
  have hdiffA : MA - mA ≤ δ * (MB - mB) := by linarith
  have hdiffB : MB - mB ≤ δ * (MA - mA) := by linarith
  have hsq : (1 - δ ^ 2) * (MA - mA) ≤ 0 := by nlinarith
  have h1d2 : 0 < 1 - δ ^ 2 := by nlinarith
  have hMA_eq_mA : MA = mA := by nlinarith
  have hMB_eq_mB : MB = mB := by nlinarith
  have hA_fix : mA = 1 - max (δ * mB) wB := by
    rw [hMA_eq_mA] at hMA
    rw [hMB_eq_mB] at hmA
    linarith
  have hB_fix : mB = 1 - δ * mA := by
    rw [hMB_eq_mB] at hMB
    rw [hMA_eq_mA] at hmB
    linarith
  have hA_val : mA = rubinsteinShareA δ wB := by
    unfold rubinsteinShareA
    have h1pd : 0 < 1 + δ := by linarith
    by_cases hbind : δ / (1 + δ) ≤ wB
    · rw [max_eq_right hbind]
      have hdmB : δ * mB ≤ wB := by
        by_contra hgt
        push Not at hgt
        have h1 : mA = 1 - δ * mB := by rw [hA_fix, max_eq_left (le_of_lt hgt)]
        have h2 : mB = 1 / (1 + δ) := by
          have : (1 + δ) * mB = 1 := by nlinarith
          exact eq_div_of_mul_eq (ne_of_gt h1pd) (by linarith)
        have h3 : δ * mB = δ / (1 + δ) := by rw [h2]; ring
        linarith
      rw [hA_fix, max_eq_right hdmB]
    · push Not at hbind
      rw [max_eq_left (le_of_lt hbind)]
      have hdmB : wB ≤ δ * mB := by
        by_contra hlt
        push Not at hlt
        have h1 : mA = 1 - wB := by rw [hA_fix, max_eq_right (le_of_lt hlt)]
        have h2 : δ * mB = δ * (1 - δ * (1 - wB)) := by rw [hB_fix, h1]
        have h3 : δ / (1 + δ) ≤ wB := by
          rw [div_le_iff₀ h1pd]
          nlinarith
        linarith
      have h1 : mA = 1 - δ * mB := by rw [hA_fix, max_eq_left hdmB]
      have h2 : (1 + δ) * mA = 1 := by nlinarith
      have h3 : mA = 1 / (1 + δ) := eq_div_of_mul_eq (ne_of_gt h1pd) (by linarith)
      rw [h3]
      field_simp [ne_of_gt h1pd]
      ring
  refine ⟨hA_val, by rw [hMA_eq_mA, hA_val], ?_, ?_⟩
  · unfold rubinsteinShareB; rw [hB_fix, hA_val]
  · unfold rubinsteinShareB; rw [hMB_eq_mB, hB_fix, hA_val]

/-- **Exact Outside-Option Binding Threshold Theorem (Outside-Option Principle):**
For `δ ∈ (0, 1)`, the sanctions outside option `wB` strictly reduces `proposerA`'s unique SPE
share below the unconstrained Rubinstein share `1 / (1 + δ)` **if and only if**
`δ / (1 + δ) < wB`. -/
theorem outside_option_binds_iff {δ wB : ℝ} (hδ0 : 0 < δ) :
    rubinsteinShareA δ wB < 1 / (1 + δ) ↔ δ / (1 + δ) < wB := by
  have h1pd : 0 < 1 + δ := by linarith
  have hident : 1 - δ / (1 + δ) = 1 / (1 + δ) := by
    field_simp [ne_of_gt h1pd]
    ring
  unfold rubinsteinShareA
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rw [max_eq_left hle, hident] at h
    exact lt_irrefl _ h
  · intro h
    rw [max_eq_right (le_of_lt h)]
    linarith

/-! ## Part 2: Exact Rational Witness (`l = 1/3`, `δ = 2/3`, Menu `{1/3, 2/5, 1/2, 3/5}`) -/

/-- Exact rational offer menu `{1/3, 2/5, 1/2, 3/5}` containing the exact splits for both the
non-binding (`3/5` at `turnA`, `2/5` at `turnB`) and binding (`1/2` at `turnA`, `1/3` at `turnB`)
sanctions regimes at `l = 1/3` (`δ = 2/3`). -/
def witnessOffers : Fin 4 → ℚ := ![1 / 3, 2 / 5, 1 / 2, 3 / 5]

/-- Concrete witness game at `wA = 0` and exact rational outside option `wB : ℚ`. -/
def witnessGame (wB : ℚ) : Game (Action 4) :=
  rubinsteinGame witnessOffers 0 wB

/-- Exact binding threshold at `l = 1/3` (`betaOfLambda (1/3) = 2/3`): `wB` binds iff `2/5 < wB`. -/
theorem witness_binding_threshold_iff (wB : ℚ) :
    rubinsteinShareA (betaOfLambda (1 / 3 : ℝ)) (wB : ℝ) <
        1 / (1 + betaOfLambda (1 / 3 : ℝ)) ↔
      (2 / 5 : ℚ) < wB := by
  rw [outside_option_binds_iff (by norm_num [betaOfLambda])]
  constructor <;> intro h
  · have hr : ((2 / 5 : ℚ) : ℝ) < (wB : ℝ) := by
      push_cast
      norm_num [betaOfLambda] at h
      linarith
    exact Rat.cast_lt.mp hr
  · have hr : ((2 / 5 : ℚ) : ℝ) < (wB : ℝ) := Rat.cast_lt.mpr h
    push_cast at hr
    norm_num [betaOfLambda]
    linarith

/-- Stationary Rubinstein strategy profile parameterized by offer index `kA` (at `turnA`),
offer index `kB` (at `turnB`), and responder B's contingent response rule `rB` / A's rule `rA`. -/
def stationaryBargainProfile (kA kB : Fin 4) (rB : Fin 4 → Resp) (rA : Fin 4 → Bool) :
    Profile (Action 4)
  | .proposerA => fun _ s =>
      match s with
      | .turnA => FinDist.pure kA
      | .turnB => FinDist.pure rA
      | .agreed _ => FinDist.pure ()
      | .sanctions => FinDist.pure ()
  | .responderB => fun _ s =>
      match s with
      | .turnA => FinDist.pure rB
      | .turnB => FinDist.pure kB
      | .agreed _ => FinDist.pure ()
      | .sanctions => FinDist.pure ()

/-- `stationaryBargainProfile` is invariant across histories with equal `h.length % 2`. -/
theorem stationaryBargainProfile_phase_invariant (kA kB : Fin 4) (rB : Fin 4 → Resp)
    (rA : Fin 4 → Bool) (i : Player) {h₁ h₂ : History (Action 4)}
    (_hlen : h₁.length % 2 = h₂.length % 2) (s : State 4) :
    stationaryBargainProfile kA kB rB rA i h₁ s =
      stationaryBargainProfile kA kB rB rA i h₂ s := by
  cases i <;> cases s <;> rfl

/-- Non-binding sanctions SPE profile (`wB = 1/3 ≤ 2/5`):
A proposes `3/5` (`idx 3`), B accepts all offers `≤ 3/5`, B proposes `2/5` (`idx 1`), A accepts
all offers `≥ 2/5`. -/
def nonBindingProfile : Profile (Action 4) :=
  stationaryBargainProfile 3 1
    (fun _ => .accept)
    (fun k => decide (2 / 5 ≤ witnessOffers k))

/-- Binding sanctions SPE profile (`wB = 1/2 > 2/5`):
A proposes `1/2` (`idx 2`), B accepts offers `≤ 1/2` and triggers sanctions (`optOut`) on `3/5`;
B proposes `1/3` (`idx 0`), A accepts all offers `≥ 1/3`. -/
def bindingProfile : Profile (Action 4) :=
  stationaryBargainProfile 2 0
    (fun k => if witnessOffers k ≤ 1 / 2 then .accept else .optOut)
    (fun _ => true)

/-- Phase profile wrapper (trivial `Unit` phase) for any `stationaryBargainProfile`. -/
def bargainPhaseProfile (kA kB : Fin 4) (rB : Fin 4 → Resp) (rA : Fin 4 → Bool) :
    Game.PhaseProfile (Action 4) Unit :=
  fun i s _ => stationaryBargainProfile kA kB rB rA i [] s

lemma bargainProfile_opponentsFactor (kA kB : Fin 4) (rB : Fin 4 → Resp) (rA : Fin 4 → Bool)
    (i : Player) :
    Game.OpponentsFactorThroughPhase (stationaryBargainProfile kA kB rB rA) i (fun _ => ())
      ((bargainPhaseProfile kA kB rB rA).opponents i) := by
  intro j _ h s
  cases j <;> cases s <;> rfl

lemma stage_agreed_const (wB : ℚ) (σ : Profile (Action 4)) (i : Player)
    (k : Fin 4) (t : ℕ) (h : History (Action 4)) :
    (witnessGame wB).stage σ i t h (.agreed k) = (splitPayoff (witnessOffers k) i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction (Action 4) (.agreed k),
        ((witnessGame wB).stageGame (.agreed k)).payoff i a =
          (splitPayoff (witnessOffers k) i : ℝ) := fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction (Action 4) (.agreed k),
        ((witnessGame wB).transition (.agreed k) a).expect
            (fun s' => (witnessGame wB).stage σ i n (⟨.agreed k, a⟩ :: h) s') =
          (splitPayoff (witnessOffers k) i : ℝ) := by
      intro a
      change (FinDist.pure (State.agreed k)).expect _ = _
      rw [FinDist.expect_pure]
      exact ih _
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

lemma stage_sanctions_const (wB : ℚ) (σ : Profile (Action 4)) (i : Player)
    (t : ℕ) (h : History (Action 4)) :
    (witnessGame wB).stage σ i t h .sanctions = (sanctionsPayoff 0 wB i : ℝ) := by
  induction t generalizing h with
  | zero =>
    unfold Game.stage
    have hconst : ∀ a : JointAction (Action 4) .sanctions,
        ((witnessGame wB).stageGame .sanctions).payoff i a =
          (sanctionsPayoff 0 wB i : ℝ) := fun _ => rfl
    rw [FinDist.expect_congr _ hconst, FinDist.expect_const]
  | succ n ih =>
    rw [Game.stage_succ]
    have hinner : ∀ a : JointAction (Action 4) .sanctions,
        ((witnessGame wB).transition .sanctions a).expect
            (fun s' => (witnessGame wB).stage σ i n (⟨.sanctions, a⟩ :: h) s') =
          (sanctionsPayoff 0 wB i : ℝ) := by
      intro a
      change (FinDist.pure (State.sanctions (m := 4))).expect _ = _
      rw [FinDist.expect_pure]
      exact ih _
    rw [FinDist.expect_congr _ hinner, FinDist.expect_const]

/-- Joint action at `turnA` where `proposerA` offers `kA` and `responderB` plays `rB`. -/
def turnAAct (kA : Fin 4) (rB : Fin 4 → Resp) : JointAction (Action 4) .turnA
  | .proposerA => kA
  | .responderB => rB

lemma jointLaw_stationary_turnA (kA kB : Fin 4) (rB : Fin 4 → Resp) (rA : Fin 4 → Bool)
    (h : History (Action 4)) :
    jointLaw (stationaryBargainProfile kA kB rB rA) h .turnA =
      FinDist.pure (turnAAct kA rB) := by
  have hlaw : jointLaw (stationaryBargainProfile kA kB rB rA) h .turnA =
      FinDist.productD (fun j : Player => FinDist.pure (turnAAct kA rB j)) := by
    unfold jointLaw
    congr 1
    funext j
    cases j <;> rfl
  rw [hlaw, FinDist.productD_pure]

lemma stationary_accepted_stream_turnA (wB : ℚ) (kA kB : Fin 4) (rB : Fin 4 → Resp)
    (rA : Fin 4 → Bool) (hAcc : rB kA = .accept) (i : Player) (t : ℕ) :
    (witnessGame wB).stream .turnA (stationaryBargainProfile kA kB rB rA) i t =
      (splitPayoff (witnessOffers kA) i : ℝ) := by
  cases t with
  | zero =>
    unfold Game.stream Game.stage
    rw [jointLaw_stationary_turnA, FinDist.expect_pure]
    change (rubinsteinPayoff witnessOffers 0 wB .turnA i (turnAAct kA rB) : ℝ) = _
    simp [rubinsteinPayoff, turnAAct, hAcc]
  | succ n =>
    unfold Game.stream
    rw [Game.stage_succ, jointLaw_stationary_turnA, FinDist.expect_pure]
    have htr : (witnessGame wB).transition .turnA (turnAAct kA rB) =
        FinDist.pure (.agreed kA) := by
      change rubinsteinTransition 4 .turnA (turnAAct kA rB) = _
      simp [rubinsteinTransition, turnAAct, hAcc]
    rw [htr, FinDist.expect_pure]
    exact stage_agreed_const wB _ i kA n _

lemma mdpJointLaw_bargain (kA kB : Fin 4) (rB : Fin 4 → Resp) (rA : Fin 4 → Bool)
    (i : Player) (s : State 4) (a : Action 4 s i) :
    Game.mdpJointLaw ((bargainPhaseProfile kA kB rB rA).opponents i) s () a =
      FinDist.pure (fun j : Player =>
        if hj : j = i then hj ▸ a
        else match s, j with
          | .turnA, .proposerA => kA
          | .turnA, .responderB => rB
          | .turnB, .proposerA => rA
          | .turnB, .responderB => kB
          | .agreed _, _ => ()
          | .sanctions, _ => ()) := by
  have h : Game.mdpJointLaw ((bargainPhaseProfile kA kB rB rA).opponents i) s () a =
      FinDist.productD (fun j : Player =>
        FinDist.pure (if hj : j = i then hj ▸ a
          else match s, j with
            | .turnA, .proposerA => kA
            | .turnA, .responderB => rB
            | .turnB, .proposerA => rA
            | .turnB, .responderB => kB
            | .agreed _, _ => ()
            | .sanctions, _ => ())) := by
    unfold Game.mdpJointLaw
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      ext x
      simp [FinDist.pure]
    · simp only [hj, ↓reduceDIte]
      cases s <;> cases j <;>
        (ext x; simp [Game.PhaseProfile.opponents, bargainPhaseProfile,
          stationaryBargainProfile, FinDist.pure])
  rw [h, FinDist.productD_pure]

/-- Bellman superharmonic value table `(vA, vB)` on `State 4 × Unit`:
assigns `(xA, 1 - xA)` at `turnA`, `(xB, 1 - xB)` at `turnB`, and exact absorbing payoffs
elsewhere. -/
def bargainBellmanTable (wB xA xB : ℚ) (i : Player) : State 4 × Unit → ℝ
  | (.turnA, _) => (splitPayoff xA i : ℝ)
  | (.turnB, _) => (splitPayoff xB i : ℝ)
  | (.agreed k, _) => (splitPayoff (witnessOffers k) i : ℝ)
  | (.sanctions, _) => (sanctionsPayoff 0 wB i : ℝ)

/-- Bellman superharmonicity for the non-binding sanctions profile (`wB = 1/3`, `l = 1/3`,
`δ = 2/3`, split `(3/5, 2/5)` at `turnA` and `(2/5, 3/5)` at `turnB`). -/
theorem nonBinding_bellman_superharmonic (i : Player) (x : State 4 × Unit) :
    (1 / 3 : ℝ) * StochasticBellman.bellman
        ((witnessGame (1 / 3)).onePlayerMDP i id
          ((bargainPhaseProfile 3 1 (fun _ => .accept)
            (fun k => decide (2 / 5 ≤ witnessOffers k))).opponents i))
        (StochasticBellman.betaNNRealOfLambda (1 / 3) (by norm_num))
        (fun y => (1 / (1 / 3 : ℝ)) * bargainBellmanTable (1 / 3) (3 / 5) (2 / 5) i y) x ≤
      bargainBellmanTable (1 / 3) (3 / 5) (2 / 5) i x := by
  classical
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ (by norm_num) (by norm_num)]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le (((witnessGame (1 / 3)).onePlayerMDP i id _).available x) _
    fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore _ (1 / 3) _ (s, ()) (⟨s, a⟩ : Σ s', Action 4 s' i) ≤ _
  unfold StochasticBellman.normalizedScore
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  rw [mdpJointLaw_bargain, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_map]
  cases s with
  | turnA =>
    cases i with
    | proposerA =>
      fin_cases a <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff,
           witnessOffers, ↓reduceDIte, show Player.responderB ≠ Player.proposerA by decide]
         norm_num)
    | responderB =>
      cases hr : a 3 <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff,
           sanctionsPayoff, witnessOffers, ↓reduceDIte, hr,
           show Player.proposerA ≠ Player.responderB by decide]
         norm_num)
  | turnB =>
    cases i with
    | proposerA =>
      cases ha : a 1 <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff,
           witnessOffers, ↓reduceDIte, ha, show Player.responderB ≠ Player.proposerA by decide,
           Bool.false_eq_true, ↓reduceIte]
         norm_num)
    | responderB =>
      fin_cases a <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, bargainBellmanTable, splitPayoff,
           witnessOffers, ↓reduceDIte, show Player.proposerA ≠ Player.responderB by decide]
         norm_num [decide_eq_true_iff])
  | agreed k =>
    cases i <;>
      (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
         rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff]
       push_cast
       linarith)
  | sanctions =>
    cases i <;>
      (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
         rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, sanctionsPayoff]
       norm_num)

/-- Bellman superharmonicity for the binding sanctions profile (`wB = 1/2`, `l = 1/3`, `δ = 2/3`,
split `(1/2, 1/2)` at `turnA` and `(1/3, 2/3)` at `turnB`). -/
theorem binding_bellman_superharmonic (i : Player) (x : State 4 × Unit) :
    (1 / 3 : ℝ) * StochasticBellman.bellman
        ((witnessGame (1 / 2)).onePlayerMDP i id
          ((bargainPhaseProfile 2 0
            (fun k => if witnessOffers k ≤ 1 / 2 then .accept else .optOut)
            (fun _ => true)).opponents i))
        (StochasticBellman.betaNNRealOfLambda (1 / 3) (by norm_num))
        (fun y => (1 / (1 / 3 : ℝ)) * bargainBellmanTable (1 / 2) (1 / 2) (1 / 3) i y) x ≤
      bargainBellmanTable (1 / 2) (1 / 2) (1 / 3) i x := by
  classical
  rw [StochasticBellman.lambda_mul_bellman_eq_normalizedBellman _ (by norm_num) (by norm_num)]
  unfold StochasticBellman.normalizedBellman
  refine Finset.sup'_le (((witnessGame (1 / 2)).onePlayerMDP i id _).available x) _
    fun act hact => ?_
  rcases x with ⟨s, u⟩
  cases u
  rcases Finset.mem_map.mp hact with ⟨a, -, rfl⟩
  change StochasticBellman.normalizedScore _ (1 / 3) _ (s, ()) (⟨s, a⟩ : Σ s', Action 4 s' i) ≤ _
  unfold StochasticBellman.normalizedScore
  rw [Game.onePlayerMDP_reward_mk, Game.onePlayerMDP_row_mk]
  unfold Game.mdpReward Game.mdpTransition
  rw [mdpJointLaw_bargain, FinDist.expect_pure, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_map]
  cases s with
  | turnA =>
    cases i with
    | proposerA =>
      fin_cases a <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, bargainBellmanTable, splitPayoff,
           sanctionsPayoff, witnessOffers, ↓reduceDIte,
           show Player.responderB ≠ Player.proposerA by decide]
         norm_num)
    | responderB =>
      cases hr : a 2 <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff,
           sanctionsPayoff, witnessOffers, ↓reduceDIte, hr,
           show Player.proposerA ≠ Player.responderB by decide]
         norm_num)
  | turnB =>
    cases i with
    | proposerA =>
      cases ha : a 0 <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff,
           witnessOffers, ↓reduceDIte, ha, show Player.responderB ≠ Player.proposerA by decide,
           Bool.false_eq_true, ↓reduceIte]
         norm_num)
    | responderB =>
      fin_cases a <;>
        (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
           rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff,
           witnessOffers, ↓reduceDIte, show Player.proposerA ≠ Player.responderB by decide,
           ↓reduceIte]
         norm_num)
  | agreed k =>
    cases i <;>
      (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
         rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, splitPayoff]
       push_cast
       linarith)
  | sanctions =>
    cases i <;>
      (simp only [witnessGame, rubinsteinGame, Game.ofRat, rubinsteinPayoff,
         rubinsteinTransition, FinDist.expect_pure, bargainBellmanTable, sanctionsPayoff]
       norm_num)

/-- **Non-Binding Sanctions Equilibrium (`wB = 1/3 ≤ 2/5`, `l = 1/3`, `δ = 2/3`):**
`nonBindingProfile` achieves exact discounted payoff `(3/5, 2/5)` at `turnA` and is a full
discounted Nash equilibrium over all arbitrary history-dependent behavioral strategies. -/
theorem witness_nonBinding_isNash :
    discounted ((witnessGame (1 / 3)).stream .turnA nonBindingProfile .proposerA) (1 / 3) =
      3 / 5 ∧
    discounted ((witnessGame (1 / 3)).stream .turnA nonBindingProfile .responderB) (1 / 3) =
      2 / 5 ∧
    IsDiscountedNash (witnessGame (1 / 3)) (1 / 3) .turnA nonBindingProfile := by
  have hA : discounted ((witnessGame (1 / 3)).stream .turnA nonBindingProfile .proposerA)
      (1 / 3) = 3 / 5 := by
    have hfn : (witnessGame (1 / 3)).stream .turnA nonBindingProfile .proposerA =
        fun _ => (3 / 5 : ℝ) := by
      funext t
      rw [nonBindingProfile, stationary_accepted_stream_turnA _ _ _ _ _ rfl]
      norm_num [splitPayoff, witnessOffers]
    rw [hfn]
    exact discounted_const (3 / 5) (1 / 3) (by norm_num) (by norm_num)
  have hB : discounted ((witnessGame (1 / 3)).stream .turnA nonBindingProfile .responderB)
      (1 / 3) = 2 / 5 := by
    have hfn : (witnessGame (1 / 3)).stream .turnA nonBindingProfile .responderB =
        fun _ => (2 / 5 : ℝ) := by
      funext t
      rw [nonBindingProfile, stationary_accepted_stream_turnA _ _ _ _ _ rfl]
      norm_num [splitPayoff, witnessOffers]
    rw [hfn]
    exact discounted_const (2 / 5) (1 / 3) (by norm_num) (by norm_num)
  refine ⟨hA, hB, ?_⟩
  rw [isDiscountedNash_iff_update]
  intro i ρ
  have hbell := (witnessGame (1 / 3)).discounted_le_of_bellman_superharmonic
    (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
    (bargainProfile_opponentsFactor 3 1 (fun _ => .accept)
      (fun k => decide (2 / 5 ≤ witnessOffers k)) i)
    ρ (by norm_num) (by norm_num) (nonBinding_bellman_superharmonic i) .turnA
  cases i
  · rw [hA]
    simpa [nonBindingProfile, bargainBellmanTable, splitPayoff] using hbell
  · rw [hB]
    have htbl : bargainBellmanTable (1 / 3) (3 / 5) (2 / 5) .responderB (.turnA, ()) = 2 / 5 := by
      norm_num [bargainBellmanTable, splitPayoff]
    rw [← htbl]
    exact hbell

/-- **Binding Sanctions Equilibrium (`wB = 1/2 > 2/5`, `l = 1/3`, `δ = 2/3`):**
`bindingProfile` achieves exact discounted payoff `(1/2, 1/2)` at `turnA` and is a full
discounted Nash equilibrium over all arbitrary history-dependent behavioral strategies. -/
theorem witness_binding_isNash :
    discounted ((witnessGame (1 / 2)).stream .turnA bindingProfile .proposerA) (1 / 3) = 1 / 2 ∧
    discounted ((witnessGame (1 / 2)).stream .turnA bindingProfile .responderB) (1 / 3) = 1 / 2 ∧
    IsDiscountedNash (witnessGame (1 / 2)) (1 / 3) .turnA bindingProfile := by
  have hAcc : (if witnessOffers 2 ≤ 1 / 2 then Resp.accept else Resp.optOut) = .accept := by
    norm_num [witnessOffers]
  have hA : discounted ((witnessGame (1 / 2)).stream .turnA bindingProfile .proposerA)
      (1 / 3) = 1 / 2 := by
    have hfn : (witnessGame (1 / 2)).stream .turnA bindingProfile .proposerA =
        fun _ => (1 / 2 : ℝ) := by
      funext t
      rw [bindingProfile, stationary_accepted_stream_turnA _ _ _ _ _ hAcc]
      norm_num [splitPayoff, witnessOffers]
    rw [hfn]
    exact discounted_const (1 / 2) (1 / 3) (by norm_num) (by norm_num)
  have hB : discounted ((witnessGame (1 / 2)).stream .turnA bindingProfile .responderB)
      (1 / 3) = 1 / 2 := by
    have hfn : (witnessGame (1 / 2)).stream .turnA bindingProfile .responderB =
        fun _ => (1 / 2 : ℝ) := by
      funext t
      rw [bindingProfile, stationary_accepted_stream_turnA _ _ _ _ _ hAcc]
      norm_num [splitPayoff, witnessOffers]
    rw [hfn]
    exact discounted_const (1 / 2) (1 / 3) (by norm_num) (by norm_num)
  refine ⟨hA, hB, ?_⟩
  rw [isDiscountedNash_iff_update]
  intro i ρ
  have hbell := (witnessGame (1 / 2)).discounted_le_of_bellman_superharmonic
    (phaseOf := fun _ => ()) (stepPhase := id) (fun _ _ => rfl)
    (bargainProfile_opponentsFactor 2 0
      (fun k => if witnessOffers k ≤ 1 / 2 then .accept else .optOut) (fun _ => true) i)
    ρ (by norm_num) (by norm_num) (binding_bellman_superharmonic i) .turnA
  cases i
  · rw [hA]
    simpa [bindingProfile, bargainBellmanTable, splitPayoff] using hbell
  · rw [hB]
    have htbl : bargainBellmanTable (1 / 2) (1 / 2) (1 / 3) .responderB (.turnA, ()) = 1 / 2 := by
      norm_num [bargainBellmanTable, splitPayoff]
    rw [← htbl]
    exact hbell

/-- **Headline Rubinstein (1982) Sanctions Witness Theorem (`l = 1/3`, `δ = 2/3`):**
Combines the exact binding threshold (`wB* = 2/5`), the non-binding split `(3/5, 2/5)` at
`wB = 1/3`, and the binding split `(1/2, 1/2)` at `wB = 1/2`. -/
theorem witness_rubinstein_sanctions :
    betaOfLambda (1 / 3 : ℝ) = 2 / 3 ∧
    rubinsteinShareA (2 / 3) (1 / 3) = 3 / 5 ∧
    rubinsteinShareA (2 / 3) (1 / 2) = 1 / 2 ∧
    IsDiscountedNash (witnessGame (1 / 3)) (1 / 3) .turnA nonBindingProfile ∧
    IsDiscountedNash (witnessGame (1 / 2)) (1 / 3) .turnA bindingProfile := by
  refine ⟨by norm_num [betaOfLambda], by norm_num [rubinsteinShareA],
    by norm_num [rubinsteinShareA], witness_nonBinding_isNash.2.2,
    witness_binding_isNash.2.2⟩

end Uniform.Examples.RubinsteinSanctions
