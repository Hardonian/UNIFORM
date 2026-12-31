/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Phase11.CommunicatingComponents

/-!
# Phase 11 (Track B.3): Grim-Trigger Communication Device & Incentive Compatibility

Constructs the explicit recursive finite-state communication & punishment architecture
for general finite `n`-player stochastic games on `Uniform.MathEconLib991.Game`:

1. **Observable-Deviation Detector with Explicit Detection Lag = 1 (`singleDeviator`,
   `firstDeviator`, `punishSuffix`)**:
   - Given a pure behavioral plan `π : History A → (s : S) → JointAction A s`, scans any
     public history `h` chronologically to identify the first unique deviator `some i`
     within exactly **1 stage** (`firstDeviator_cons_dev`) and resets the punishment clock
     to empty suffix `punishSuffix = []`.
2. **Grim-Trigger Profile (`grimTriggerProfile`) & Exact Stage-Sum Bounds**:
   - On-path identity: `grimTrigger_stage_onPath` proves `grimTriggerProfile π pun`
     reproduces `pureProfile π` identically at every stage.
   - Post-detection identity: `grimTrigger_stage_postDev` proves that immediately after
     detection (`firstDeviator = some i`, `punishSuffix = []`), any unilateral deviation `τ`
     faces `pun i` on the post-detection suffix history.
   - `sum_stage_grimTrigger_dev_le`: proves the exact finite-horizon `n`-stage upper bound
     accounting for the 1-stage detection lag (`+ 2 * B * (N_play + N_pun + 1)`).
3. **Cesàro & Discounted Incentive Compatibility (`grimTrigger_isUniformEquilibriumPayoff`,
   `grimTrigger_isUniformCorrelatedEquilibriumPayoff`)**:
   - Transfers uniform Cesàro incentive compatibility to joint Cesàro + normalized
     `λ`-discounted delivery via `hasUniformCorrelatedPayoffs_iff_joint`, preserving the
     explicit `1 / λ` scaling guard (`unnormalizedDiscounted_correlatedStream`).
4. **Public-Lottery Finite-State Communication Device**
   (`grimTrigger_convex_isUniformCorrelatedEquilibriumPayoff`):
   - Reuses `CorrelationDevice.mixture` and `isUniformCorrelatedEquilibriumPayoff_convex`
     to realize any finite convex combination of individually rational pure plans as a
     uniform correlated equilibrium payoff.
5. **Universal Two-Player Mertens--Neyman Grim-Trigger Folk Theorem
   (`exists_uniformEquilibrium_twoPlayer_of_irPurePlan`,
   `exists_uniformCorrelatedEquilibrium_twoPlayer_of_irPurePlan`)**:
   - On **every** finite 2-player stochastic game (arbitrary non-absorbing state graph),
     the Mertens--Neyman correlated minmax punishing strategy from `CorrelatedMinmax`
     is a single-player behavioral strategy of opponent `1 - i`, so every individually
     rational pure plan (dominating `vMinmax` at all one-step deviation states) yields a
     uniform Nash equilibrium and uniform correlated equilibrium payoff.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.style.openClassical false

open Finset
open scoped Classical
open Uniform.MathEconLib991
open Uniform.Phase10.MertensNeyman1981
open Uniform.Phase10.SolanVieille2002CE
open Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.MertensNeymanProof
open Uniform.Phase11.CorrelatedMinmax
open Uniform.Phase11.CommunicatingComponents

namespace Uniform.Phase11.GrimTriggerCE

/-! ## Section 1: Pure Behavioral Plans & 1-Stage Observable-Deviation Detection -/

section GrimTrigger

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- A deterministic (pure) behavioral play plan specifying a joint action at every history
and state. -/
abbrev PurePlan (A : S → I → Type) := History A → (s : S) → JointAction A s

/-- Behavioral strategy profile corresponding to a pure plan `π`. -/
def pureProfile (π : PurePlan A) : Profile A :=
  fun i h s => FinDist.pure (π h s i)

lemma jointLaw_pureProfile (π : PurePlan A) (h : History A) (s : S) :
    jointLaw (pureProfile π) h s = FinDist.pure (π h s) := by
  ext a
  unfold jointLaw pureProfile FinDist.productD FinDist.pure
  dsimp only
  by_cases ha : π h s = a
  · subst ha
    simp
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : I, π h s i ≠ a i := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma expect_jointLaw_update_pure (π : PurePlan A) (i : I) (τ : Strategy A i)
    (h : History A) (s : S) (f : JointAction A s → ℝ) :
    (jointLaw (Function.update (pureProfile π) i τ) h s).expect f =
      (τ h s).expect (fun b => f (Function.update (π h s) i b)) := by
  let upd : A s i → JointAction A s := fun b => Function.update (π h s) i b
  have hinj : Function.Injective upd := by
    intro b₁ b₂ heq
    have := congrFun heq i
    simpa [upd] using this
  have hpmf_upd : ∀ b : A s i,
      (jointLaw (Function.update (pureProfile π) i τ) h s).pmf (upd b) = (τ h s).pmf b := by
    intro b
    unfold jointLaw FinDist.productD
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hself : (Function.update (pureProfile π) i τ i h s).pmf (upd b i) = (τ h s).pmf b := by
      simp [upd]
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (Function.update (pureProfile π) i τ j h s).pmf (upd b j) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update_of_ne hne, pureProfile, upd, FinDist.pure]
    rw [hself, hrest, mul_one]
  have hpmf_zero : ∀ a : JointAction A s, a ∉ Finset.univ.image upd →
      (jointLaw (Function.update (pureProfile π) i τ) h s).pmf a = 0 := by
    intro a ha
    have hex : ∃ j : I, j ≠ i ∧ π h s j ≠ a j := by
      by_contra hall
      push Not at hall
      apply ha
      refine Finset.mem_image.mpr ⟨a i, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [upd]
      · simp [upd, Function.update_of_ne hj, hall j hj]
    obtain ⟨j, hji, hne⟩ := hex
    unfold jointLaw FinDist.productD
    dsimp only
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by
      simp [Function.update_of_ne hji, pureProfile, FinDist.pure, hne])
  unfold FinDist.expect
  have hsub : (∑ a ∈ Finset.univ.image upd,
        (jointLaw (Function.update (pureProfile π) i τ) h s).pmf a * f a) =
      ∑ a : JointAction A s,
        (jointLaw (Function.update (pureProfile π) i τ) h s).pmf a * f a := by
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
    rw [hpmf_zero a ha, zero_mul]
  rw [← hsub, Finset.sum_image (fun b₁ _ b₂ _ heq => hinj heq)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hpmf_upd b]

/-- Detect whether a single unique player deviated from recommended joint action `a_rec` to
observed joint action `a_obs`. -/
def singleDeviator {s : S} (a_rec a_obs : JointAction A s) : Option I :=
  if h : ∃ i : I, a_obs i ≠ a_rec i ∧ ∀ j : I, j ≠ i → a_obs j = a_rec j then
    some (Classical.choose h)
  else none

lemma singleDeviator_self {s : S} (a : JointAction A s) :
    singleDeviator a a = none := by
  unfold singleDeviator
  simp

lemma singleDeviator_update_ne {s : S} (a : JointAction A s) (i : I) {b : A s i}
    (hb : b ≠ a i) :
    singleDeviator a (Function.update a i b) = some i := by
  unfold singleDeviator
  have hex : ∃ k : I, Function.update a i b k ≠ a k ∧
      ∀ j : I, j ≠ k → Function.update a i b j = a j :=
    ⟨i, by simpa using hb, fun j hj => Function.update_of_ne hj b a⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  have hspec := Classical.choose_spec hex
  by_contra hne
  have heq : Function.update a i b (Classical.choose hex) = a (Classical.choose hex) :=
    Function.update_of_ne hne b a
  exact hspec.1 heq

/-- Chronological first-deviator scanner on newest-first public histories `History A`.
Returns `none` if no deviation has occurred yet, and `some i` immediately after player `i`
commits the first unilateral deviation (explicit detection lag = 1 stage). -/
def firstDeviator (π : PurePlan A) : History A → Option I
  | [] => none
  | ⟨s, a⟩ :: rest =>
      match firstDeviator π rest with
      | some d => some d
      | none => singleDeviator (π rest s) a

/-- Post-detection suffix history: records all stages strictly after the detection stage,
starting from `[]` immediately upon detection. -/
def punishSuffix (π : PurePlan A) : History A → History A
  | [] => []
  | ⟨s, a⟩ :: rest =>
      if (firstDeviator π rest).isSome then ⟨s, a⟩ :: punishSuffix π rest else []

@[simp]
lemma firstDeviator_nil (π : PurePlan A) : firstDeviator π [] = none := rfl

@[simp]
lemma punishSuffix_nil (π : PurePlan A) : punishSuffix π [] = [] := rfl

lemma firstDeviator_cons_onPath (π : PurePlan A) {h : History A}
    (hh : firstDeviator π h = none) (s : S) :
    firstDeviator π (⟨s, π h s⟩ :: h) = none := by
  simp [firstDeviator, hh, singleDeviator_self]

lemma firstDeviator_cons_dev (π : PurePlan A) {h : History A}
    (hh : firstDeviator π h = none) (s : S) (i : I) {b : A s i} (hb : b ≠ π h s i) :
    firstDeviator π (⟨s, Function.update (π h s) i b⟩ :: h) = some i ∧
      punishSuffix π (⟨s, Function.update (π h s) i b⟩ :: h) = [] := by
  constructor
  · simp [firstDeviator, hh, singleDeviator_update_ne (π h s) i hb]
  · simp [punishSuffix, hh]

lemma firstDeviator_append_some (π : PurePlan A) {h₀ : History A} {d : I}
    (hh₀ : firstDeviator π h₀ = some d) (h_post : History A) :
    firstDeviator π (h_post ++ h₀) = some d := by
  induction h_post with
  | nil => simpa using hh₀
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp [firstDeviator, ih]

lemma punishSuffix_append_some (π : PurePlan A) {h₀ : History A} {d : I}
    (hh₀ : firstDeviator π h₀ = some d) (hsuf : punishSuffix π h₀ = []) (h_post : History A) :
    punishSuffix π (h_post ++ h₀) = h_post := by
  induction h_post with
  | nil => simpa using hsuf
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp [punishSuffix, firstDeviator_append_some π hh₀ xs, ih]

/-- **Grim-Trigger Profile (`grimTriggerProfile π pun`):**
Follows the pure plan `π` while `firstDeviator π h = none`; the instant player `d` commits
an observable unilateral deviation (`firstDeviator π h = some d`, lag = 1 stage), switches
permanently to the punishing profile `pun d` evaluated on `punishSuffix π h`. -/
def grimTriggerProfile (π : PurePlan A) (pun : I → Profile A) : Profile A :=
  fun j h s =>
    match firstDeviator π h with
    | none => FinDist.pure (π h s j)
    | some d => pun d j (punishSuffix π h) s

/-- Shift a strategy `τ : Strategy A i` to post-detection histories following `h₀`. -/
def postDev (h₀ : History A) {i : I} (τ : Strategy A i) : Strategy A i :=
  fun h_post s => τ (h_post ++ h₀) s

/-- Exact on-path stage identity: without deviations, `grimTriggerProfile π pun` agrees
identically with `pureProfile π`. -/
lemma grimTrigger_stage_onPath (G : Game A) (π : PurePlan A) (pun : I → Profile A) (i : I) :
    ∀ (t : ℕ) (h : History A), firstDeviator π h = none → ∀ (s : S),
      G.stage (grimTriggerProfile π pun) i t h s = G.stage (pureProfile π) i t h s
  | 0, h, hh, s => by
    unfold Game.stage
    have hlaw : jointLaw (grimTriggerProfile π pun) h s = jointLaw (pureProfile π) h s := by
      unfold jointLaw
      congr 1
      funext j
      simp [grimTriggerProfile, pureProfile, hh]
    rw [hlaw]
  | t + 1, h, hh, s => by
    unfold Game.stage
    have hlaw : jointLaw (grimTriggerProfile π pun) h s = FinDist.pure (π h s) := by
      have heq : jointLaw (grimTriggerProfile π pun) h s = jointLaw (pureProfile π) h s := by
        unfold jointLaw
        congr 1
        funext j
        simp [grimTriggerProfile, pureProfile, hh]
      rw [heq, jointLaw_pureProfile]
    rw [hlaw, jointLaw_pureProfile, FinDist.expect_pure, FinDist.expect_pure]
    refine FinDist.expect_congr _ fun s' => ?_
    exact grimTrigger_stage_onPath G π pun i t (⟨s, π h s⟩ :: h)
      (firstDeviator_cons_onPath π hh s) s'

/-- Exact post-detection stage identity: once player `i` is flagged at `h₀` with reset
punishment clock `punishSuffix π h₀ = []`, any deviation `τ` faces `pun i` on `postDev h₀ τ`. -/
lemma grimTrigger_stage_postDev (G : Game A) (π : PurePlan A) (pun : I → Profile A)
    (i : I) (τ : Strategy A i) {h₀ : History A}
    (hh₀ : firstDeviator π h₀ = some i) (hsuf : punishSuffix π h₀ = []) :
    ∀ (t : ℕ) (h_post : History A) (s : S),
      G.stage (Function.update (grimTriggerProfile π pun) i τ) i t (h_post ++ h₀) s =
        G.stage (Function.update (pun i) i (postDev h₀ τ)) i t h_post s
  | 0, h_post, s => by
    unfold Game.stage
    have hlaw : jointLaw (Function.update (grimTriggerProfile π pun) i τ) (h_post ++ h₀) s =
        jointLaw (Function.update (pun i) i (postDev h₀ τ)) h_post s := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [postDev]
      · simp [Function.update_of_ne hj, grimTriggerProfile,
          firstDeviator_append_some π hh₀ h_post,
          punishSuffix_append_some π hh₀ hsuf h_post]
    rw [hlaw]
  | t + 1, h_post, s => by
    unfold Game.stage
    have hlaw : jointLaw (Function.update (grimTriggerProfile π pun) i τ) (h_post ++ h₀) s =
        jointLaw (Function.update (pun i) i (postDev h₀ τ)) h_post s := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp [postDev]
      · simp [Function.update_of_ne hj, grimTriggerProfile,
          firstDeviator_append_some π hh₀ h_post,
          punishSuffix_append_some π hh₀ hsuf h_post]
    rw [hlaw]
    refine FinDist.expect_congr _ fun a => FinDist.expect_congr _ fun s' => ?_
    exact grimTrigger_stage_postDev G π pun i τ hh₀ hsuf t (⟨s, a⟩ :: h_post) s'

/-- **Exact Finite-Horizon Grim-Trigger Deviation Bound (Detection Lag = 1):**
Under uniform on-path Cesàro convergence to `v` (threshold `N_play`), uniform punishment
to `w_pun` (threshold `N_pun`), and one-step individual rationality `w_pun s' i ≤ v s i`
at every state `s'` reachable by a unilateral deviation, every unilateral strategy `τ` of
player `i` gains at most `2 * n * δ + 2 * B * (N_play + N_pun + 1)` in total `n`-stage
payoff over `pureProfile π`. -/
lemma sum_stage_grimTrigger_dev_le (G : Game A) (π : PurePlan A) (pun : I → Profile A)
    (v w_pun : S → I → ℝ) (i : I) (τ : Strategy A i) {δ B : ℝ} {N_play N_pun : ℕ}
    (hδ : 0 ≤ δ) (hBG : G.payoffBound ≤ B)
    (hBv : ∀ s, |v s i| ≤ B) (hBw : ∀ s, |w_pun s i| ≤ B)
    (hPlay : ∀ h s, firstDeviator π h = none → ∀ m ≥ N_play,
      |average (fun t => G.stage (pureProfile π) i t h s) m - v s i| ≤ δ)
    (hPun : ∀ s' m, N_pun ≤ m → ∀ τ' : Strategy A i,
      average (G.stream s' (Function.update (pun i) i τ') i) m ≤ w_pun s' i + δ)
    (hIR : ∀ h s, firstDeviator π h = none → ∀ (b : A s i) (s' : S),
      0 < (G.transition s (Function.update (π h s) i b)).pmf s' → w_pun s' i ≤ v s i) :
    ∀ (n : ℕ) (h : History A), firstDeviator π h = none → ∀ (s : S),
      (∑ t ∈ Finset.range n,
          G.stage (Function.update (grimTriggerProfile π pun) i τ) i t h s) ≤
        (∑ t ∈ Finset.range n, G.stage (pureProfile π) i t h s) +
          2 * (n : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ) := by
  have hB0 : 0 ≤ B := le_trans G.payoffBound_nonneg hBG
  intro n
  induction n with
  | zero =>
    intro h _ s
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    positivity
  | succ n ih =>
    intro h hh s
    rw [sum_range_succ_stage]
    have hlaw_eq : jointLaw (Function.update (grimTriggerProfile π pun) i τ) h s =
        jointLaw (Function.update (pureProfile π) i τ) h s := by
      unfold jointLaw
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, grimTriggerProfile, pureProfile, hh]
    rw [hlaw_eq, expect_jointLaw_update_pure, expect_jointLaw_update_pure, ← FinDist.expect_add]
    -- Compare pointwise for every action `b : A s i` against the RHS!
    have hpt : ∀ b : A s i,
        (G.stageGame s).payoff i (Function.update (π h s) i b) +
          (G.transition s (Function.update (π h s) i b)).expect (fun s' =>
            ∑ t ∈ Finset.range n,
              G.stage (Function.update (grimTriggerProfile π pun) i τ) i t
                (⟨s, Function.update (π h s) i b⟩ :: h) s') ≤
        (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) +
          2 * ((n + 1 : ℕ) : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ) := by
      intro b
      by_cases hb : b = π h s i
      · -- Case 1: player `i` obeys `π h s i` at this stage!
        subst hb
        have hupd_self : Function.update (π h s) i (π h s i) = π h s := by
          simp
        rw [hupd_self]
        have hrhs_split :
            (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) =
              (G.stageGame s).payoff i (π h s) +
                (G.transition s (π h s)).expect (fun s' =>
                  ∑ t ∈ Finset.range n, G.stage (pureProfile π) i t (⟨s, π h s⟩ :: h) s') := by
          rw [sum_range_succ_stage, jointLaw_pureProfile, FinDist.expect_pure, FinDist.expect_pure]
        rw [hrhs_split]
        have hnext_none : firstDeviator π (⟨s, π h s⟩ :: h) = none :=
          firstDeviator_cons_onPath π hh s
        have htail :
            (G.transition s (π h s)).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                G.stage (Function.update (grimTriggerProfile π pun) i τ) i t
                  (⟨s, π h s⟩ :: h) s') ≤
            (G.transition s (π h s)).expect (fun s' =>
              ∑ t ∈ Finset.range n, G.stage (pureProfile π) i t (⟨s, π h s⟩ :: h) s') +
              (2 * (n : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ)) := by
          have hstep :
              (G.transition s (π h s)).expect (fun s' =>
                ∑ t ∈ Finset.range n,
                  G.stage (Function.update (grimTriggerProfile π pun) i τ) i t
                    (⟨s, π h s⟩ :: h) s') ≤
              (G.transition s (π h s)).expect (fun s' =>
                (∑ t ∈ Finset.range n, G.stage (pureProfile π) i t (⟨s, π h s⟩ :: h) s') +
                  (2 * (n : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ))) := by
            refine FinDist.expect_mono _ fun s' => ?_
            have hih := ih (⟨s, π h s⟩ :: h) hnext_none s'
            linarith
          simpa only [FinDist.expect_add, FinDist.expect_const] using hstep
        push_cast at htail ⊢
        linarith
      · -- Case 2: player `i` deviates (`b ≠ π h s i`) — detected in 1 stage, then punished!
        let h_det : History A := ⟨s, Function.update (π h s) i b⟩ :: h
        have hdet := firstDeviator_cons_dev π hh s i hb
        have hstage0 : (G.stageGame s).payoff i (Function.update (π h s) i b) ≤ B :=
          le_trans (le_abs_self _) (le_trans (G.abs_payoff_le_payoffBound _ _ _) hBG)
        -- Bound the post-detection `n`-stage sum for every reachable `s'`!
        have hpost_exp :
            (G.transition s (Function.update (π h s) i b)).expect (fun s' =>
              ∑ t ∈ Finset.range n,
                G.stage (Function.update (grimTriggerProfile π pun) i τ) i t h_det s') ≤
            (n : ℝ) * (v s i + δ) + 2 * B * (N_pun : ℝ) := by
          have hconst : (G.transition s (Function.update (π h s) i b)).expect
              (fun _ => (n : ℝ) * (v s i + δ) + 2 * B * (N_pun : ℝ)) =
              (n : ℝ) * (v s i + δ) + 2 * B * (N_pun : ℝ) :=
            FinDist.expect_const _ _
          rw [← hconst]
          unfold FinDist.expect
          refine Finset.sum_le_sum fun s' _ => ?_
          have hnn := (G.transition s (Function.update (π h s) i b)).nonneg s'
          rcases hnn.eq_or_lt with hz | hpos
          · rw [← hz, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            dsimp only
            have hir : w_pun s' i ≤ v s i := hIR h s hh b s' hpos
            have hsum_eq :
                (∑ t ∈ Finset.range n,
                  G.stage (Function.update (grimTriggerProfile π pun) i τ) i t h_det s') =
                ∑ t ∈ Finset.range n,
                  G.stream s' (Function.update (pun i) i (postDev h_det τ)) i t := by
              refine Finset.sum_congr rfl fun t _ => ?_
              unfold Game.stream
              simpa [h_det] using grimTrigger_stage_postDev G π pun i τ hdet.1 hdet.2 t [] s'
            rw [hsum_eq]
            by_cases hn_ge : N_pun ≤ n
            · by_cases hn0 : n = 0
              · subst hn0
                simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
                positivity
              · have havg := hPun s' n hn_ge (postDev h_det τ)
                unfold average at havg
                have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
                have hmul := (div_le_iff₀ hnpos).mp havg
                have h1 : (n : ℝ) * (w_pun s' i + δ) ≤ (n : ℝ) * (v s i + δ) :=
                  mul_le_mul_of_nonneg_left (by linarith only [hir]) hnpos.le
                have h2 : 0 ≤ 2 * B * (N_pun : ℝ) := by positivity
                linarith only [hmul, h1, h2]
            · -- `n < N_pun`: crude stage bound!
              have hlt : n ≤ N_pun := by omega
              have hcrude :
                  (∑ t ∈ Finset.range n,
                    G.stream s' (Function.update (pun i) i (postDev h_det τ)) i t) ≤
                    (n : ℝ) * B := by
                calc _ ≤ ∑ _t ∈ Finset.range n, B := Finset.sum_le_sum fun t _ =>
                      le_trans (le_abs_self _) (le_trans (G.abs_stream_le_payoffBound _ _ _ _) hBG)
                  _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
              have hv_lo : -B ≤ v s i := (abs_le.mp (hBv s)).1
              have hleR : (n : ℝ) ≤ (N_pun : ℝ) := by exact_mod_cast hlt
              have h1 : (n : ℝ) * (2 * B) ≤ 2 * B * (N_pun : ℝ) := by nlinarith
              have h2 : (n : ℝ) * B ≤ (n : ℝ) * v s i + (n : ℝ) * (2 * B) := by nlinarith
              have h3 : 0 ≤ (n : ℝ) * δ := by positivity
              linarith
        -- Lower-bound the on-path `(n + 1)`-stage sum `∑_{t < n + 1} G.stage (pureProfile π)`!
        have hon_lo :
            ((n + 1 : ℕ) : ℝ) * (v s i - δ) - 2 * B * (N_play : ℝ) ≤
              ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s := by
          by_cases hm : N_play ≤ n + 1
          · have havg := hPlay h s hh (n + 1) hm
            have hlo := (abs_le.mp havg).1
            unfold average at hlo
            have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hlo' : v s i - δ ≤ (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) /
                ((n + 1 : ℕ) : ℝ) := by
              rw [sub_eq_add_neg, add_comm]
              exact le_sub_iff_add_le.mp hlo
            have hmul := (le_div_iff₀ hpos).mp hlo'
            have hnn : 0 ≤ 2 * B * (N_play : ℝ) := by positivity
            linarith only [hmul, hnn]
          · have hlt : n + 1 ≤ N_play := by omega
            have hcrude : -(((n + 1 : ℕ) : ℝ) * B) ≤
                ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s := by
              calc -(((n + 1 : ℕ) : ℝ) * B)
                  = ∑ _t ∈ Finset.range (n + 1), (-B) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s :=
                    Finset.sum_le_sum fun t _ =>
                      (abs_le.mp (le_trans (G.abs_stage_le_payoffBound (pureProfile π) i t h s)
                        hBG)).1
            have hv_hi : v s i ≤ B := (abs_le.mp (hBv s)).2
            have hleR : ((n + 1 : ℕ) : ℝ) ≤ (N_play : ℝ) := by exact_mod_cast hlt
            have h1 : ((n + 1 : ℕ) : ℝ) * (2 * B) ≤ 2 * B * (N_play : ℝ) := by nlinarith
            have h2 : ((n + 1 : ℕ) : ℝ) * v s i - ((n + 1 : ℕ) : ℝ) * (2 * B) ≤
                -(((n + 1 : ℕ) : ℝ) * B) := by nlinarith
            have h3 : 0 ≤ ((n + 1 : ℕ) : ℝ) * δ := by positivity
            linarith
        have hv_lo : -B ≤ v s i := (abs_le.mp (hBv s)).1
        push_cast at hon_lo ⊢
        linarith
    have hconst : (τ h s).expect (fun _ =>
        (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) +
          2 * ((n + 1 : ℕ) : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ)) =
        (∑ t ∈ Finset.range (n + 1), G.stage (pureProfile π) i t h s) +
          2 * ((n + 1 : ℕ) : ℝ) * δ + 2 * B * ((N_play + N_pun + 1 : ℕ) : ℝ) :=
      FinDist.expect_const _ _
    rw [← hconst]
    exact FinDist.expect_mono _ hpt

/-! ## Section 2: Uniform Equilibrium & Correlated Equilibrium via Grim Trigger -/

/-- A pure plan `π` uniformly delivers target vector `v : S → I → ℝ` across all on-path
histories (`firstDeviator π h = none`). -/
def IsUniformPurePlan (G : Game A) (π : PurePlan A) (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N_play : ℕ, 0 < N_play ∧
    ∀ h s i, firstDeviator π h = none → ∀ m ≥ N_play,
      |average (fun t => G.stage (pureProfile π) i t h s) m - v s i| ≤ ε

/-- Player `i` can be uniformly punished down to `w_i : S → ℝ` by a behavioral profile in `G`. -/
def CanUniformlyPunish (G : Game A) (i : I) (w_i : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (pun_i : Profile A) (N_pun : ℕ), 0 < N_pun ∧
    ∀ s m, N_pun ≤ m → ∀ τ : Strategy A i,
      average (G.stream s (Function.update pun_i i τ) i) m ≤ w_i s + ε

/-- One-step individual rationality of pure plan `π` with payoff `v` against threat vector
`w_pun`: every state `s'` reachable by any unilateral action deviation from `π h s` has
punishment ceiling `w_pun s' i ≤ v s i`. -/
def IsOneStepIR (G : Game A) (π : PurePlan A) (v w_pun : S → I → ℝ) : Prop :=
  ∀ h s i, firstDeviator π h = none → ∀ (b : A s i) (s' : S),
    0 < (G.transition s (Function.update (π h s) i b)).pmf s' → w_pun s' i ≤ v s i

/-- **Grim-Trigger Uniform Equilibrium Theorem (Arbitrary Finite Graphs):**
Any pure plan `π` that uniformly delivers `v`, is one-step individually rational against
uniformly enforceable punishment threats `w_pun`, yields a full uniform equilibrium payoff
`G.IsUniformEquilibriumPayoff v` (joint Cesàro + normalized `λ`-discounted). -/
theorem grimTrigger_isUniformEquilibriumPayoff (G : Game A) (π : PurePlan A)
    (v w_pun : S → I → ℝ)
    (hPlay : IsUniformPurePlan G π v)
    (hPun : ∀ i : I, CanUniformlyPunish G i (fun s => w_pun s i))
    (hIR : IsOneStepIR G π v w_pun) :
    G.IsUniformEquilibriumPayoff v := by
  refine (Game.hasUniformPayoffs_iff_joint G v).mp fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N_play, hN_play_pos, hPlay_bd⟩ := hPlay (ε / 3) hε3
  have hPun_ex : ∀ i : I, ∃ (pun_i : Profile A) (N_pun : ℕ), 0 < N_pun ∧
      ∀ s m, N_pun ≤ m → ∀ τ : Strategy A i,
        average (G.stream s (Function.update pun_i i τ) i) m ≤ w_pun s i + ε / 3 :=
    fun i => hPun i (ε / 3) hε3
  choose pun N_pun_of hN_pun_pos hPun_bd using hPun_ex
  let N_pun_max : ℕ := Finset.univ.sup N_pun_of
  let Bv : ℝ := ∑ s : S, ∑ i : I, |v s i|
  let Bw : ℝ := ∑ s : S, ∑ i : I, |w_pun s i|
  let B : ℝ := G.payoffBound + Bv + Bw + 1
  have hBv0 : 0 ≤ Bv := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hBw0 : 0 ≤ Bw := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB0 : 0 ≤ B := by linarith [G.payoffBound_nonneg]
  have hBG : G.payoffBound ≤ B := by linarith
  have hBv_le : ∀ s i, |v s i| ≤ B := fun s i => by
    have h1 := Game.abs_target_le_sum v s i
    linarith [G.payoffBound_nonneg]
  have hBw_le : ∀ s i, |w_pun s i| ≤ B := fun s i => by
    have h1 := Game.abs_target_le_sum w_pun s i
    linarith [G.payoffBound_nonneg]
  let N_lag : ℕ := Nat.ceil (6 * B * ((N_play + N_pun_max + 1 : ℕ) : ℝ) / ε) + 1
  let N : ℕ := max N_play N_lag
  have hN_pos : 0 < N := lt_of_lt_of_le hN_play_pos (le_max_left _ _)
  refine ⟨grimTriggerProfile π pun, N, hN_pos, fun n hn => ?_⟩
  rw [Game.delivers_iff]
  intro s i
  have hn_play : N_play ≤ n := le_trans (le_max_left _ _) hn
  have hn_lag : N_lag ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hN_pos hn)
  have hbase_eq : G.stream s (grimTriggerProfile π pun) i = G.stream s (pureProfile π) i := by
    funext t
    exact grimTrigger_stage_onPath G π pun i t [] (firstDeviator_nil π) s
  constructor
  · rw [hbase_eq]
    have h1 : |average (G.stream s (pureProfile π) i) n - v s i| ≤ ε / 3 :=
      hPlay_bd [] s i (firstDeviator_nil π) n hn_play
    linarith
  · intro τ
    have hN_i_le : N_pun_of i ≤ N_pun_max := Finset.le_sup (Finset.mem_univ i)
    have hPun_i : ∀ s' m, N_pun_max ≤ m → ∀ τ' : Strategy A i,
        average (G.stream s' (Function.update (pun i) i τ') i) m ≤ w_pun s' i + ε / 3 :=
      fun s' m hm τ' => hPun_bd i s' m (le_trans hN_i_le hm) τ'
    have hsum := sum_stage_grimTrigger_dev_le G π pun v w_pun i τ
      hε3.le hBG (fun s' => hBv_le s' i) (fun s' => hBw_le s' i)
      (fun h s' hh m hm => hPlay_bd h s' i hh m hm) hPun_i
      (fun h s' hh b s'' hpos => hIR h s' i hh b s'' hpos)
      n [] (firstDeviator_nil π) s
    have hlag_eps : 2 * B * ((N_play + N_pun_max + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ε / 3 := by
      have hceil : 6 * B * ((N_play + N_pun_max + 1 : ℕ) : ℝ) / ε ≤ (n : ℝ) := by
        have h1 : 6 * B * ((N_play + N_pun_max + 1 : ℕ) : ℝ) / ε ≤
            (Nat.ceil (6 * B * ((N_play + N_pun_max + 1 : ℕ) : ℝ) / ε) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (6 * B * ((N_play + N_pun_max + 1 : ℕ) : ℝ) / ε) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ _) hn_lag)
        linarith
      rw [div_le_iff₀ hn_pos]
      have h3 := (div_le_iff₀ hε).mp hceil
      linarith
    rw [hbase_eq]
    unfold average Game.stream
    have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
    rw [add_div, add_div] at hdiv
    have hmid : 2 * (n : ℝ) * (ε / 3) / (n : ℝ) = 2 * (ε / 3) := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne]
    rw [hmid] at hdiv
    linarith

/-- **Grim-Trigger Uniform Correlated Equilibrium Theorem:**
Every individually rational pure plan yields a uniform correlated equilibrium payoff
(preserving both Cesàro average and normalized `λ`-discounted delivery, plus the `1 / λ`
scaling guard `unnormalizedDiscounted_correlatedStream`). -/
theorem grimTrigger_isUniformCorrelatedEquilibriumPayoff (G : Game A) (π : PurePlan A)
    (v w_pun : S → I → ℝ)
    (hPlay : IsUniformPurePlan G π v)
    (hPun : ∀ i : I, CanUniformlyPunish G i (fun s => w_pun s i))
    (hIR : IsOneStepIR G π v w_pun) :
    IsUniformCorrelatedEquilibriumPayoff G v :=
  isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G
    (grimTrigger_isUniformEquilibriumPayoff G π v w_pun hPlay hPun hIR)

/-- **Recursive Finite-State Public-Lottery + Grim-Trigger Communication Device:**
Given any finite family of individually rational pure plans `(π_k, v_k)` and any public
lottery `p : FinDist K`, the mixture correlation device (`CorrelationDevice.mixture`)
delivers the convex combination `∑ k, p k * v_k` as a uniform correlated equilibrium
payoff on `G` (simultaneously for Cesàro averages and normalized `λ`-discounted payoffs). -/
theorem grimTrigger_convex_isUniformCorrelatedEquilibriumPayoff {K : Type} [Fintype K]
    (G : Game A) (p : FinDist K) (π : K → PurePlan A) (v : K → S → I → ℝ) (w_pun : S → I → ℝ)
    (hPlay : ∀ k, IsUniformPurePlan G (π k) (v k))
    (hPun : ∀ i : I, CanUniformlyPunish G i (fun s => w_pun s i))
    (hIR : ∀ k, IsOneStepIR G (π k) (v k) w_pun) :
    IsUniformCorrelatedEquilibriumPayoff G (fun s i => p.expect fun k => v k s i) :=
  isUniformCorrelatedEquilibriumPayoff_convex G p v fun k =>
    grimTrigger_isUniformCorrelatedEquilibriumPayoff G (π k) (v k) w_pun
      (hPlay k) hPun (hIR k)

end GrimTrigger

/-! ## Section 3: Universal Two-Player Mertens--Neyman Grim-Trigger Punishment -/

section TwoPlayerPunishment

variable {S : Type} [Fintype S] [DecidableEq S]
variable {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- In a 2-player game, the unique opponent of player `i : Fin 2` is `1 - i`. -/
def otherPlayer (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

lemma otherPlayer_ne (i : Fin 2) : otherPlayer i ≠ i := by
  fin_cases i <;> decide

lemma otherPlayer_eq_of_ne {i j : Fin 2} (h : j ≠ i) : j = otherPlayer i := by
  fin_cases i <;> fin_cases j <;> simp_all [otherPlayer]

/-- Convert an opponent strategy `σ₁` in `coalitionGame G i` (whose opponent coalition
`Fin 2 \ {i}` has cardinality 1) into a genuine single-player strategy of `otherPlayer i`
in `G`. -/
def toCoalitionHist (i : Fin 2) (h : History A) : History (coalitionGameAct A i) :=
  h.map fun x =>
    ⟨x.1, twoAct (A := coalitionGameAct A i) (x.2 i) (fun j => x.2 j.1)⟩

def fromCoalitionHist (i : Fin 2) (h : History (coalitionGameAct A i)) : History A :=
  h.map fun x => ⟨x.1, combineCoalitionAct i (x.2 0) (x.2 1)⟩

lemma fromCoalitionHist_toCoalitionHist (i : Fin 2) (h : History A) :
    fromCoalitionHist i (toCoalitionHist i h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [toCoalitionHist, fromCoalitionHist, List.map_cons]
    refine congrArg₂ List.cons (Sigma.ext rfl (heq_of_eq ?_)) ih
    funext j
    dsimp only [combineCoalitionAct]
    split_ifs with hj
    · subst hj; simp [twoAct]
    · simp [twoAct]

lemma toCoalitionHist_fromCoalitionHist (i : Fin 2) (h : History (coalitionGameAct A i)) :
    toCoalitionHist i (fromCoalitionHist i h) = h := by
  induction h with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s, a⟩
    simp only [toCoalitionHist, fromCoalitionHist, List.map_cons]
    refine congrArg₂ List.cons (Sigma.ext rfl (heq_of_eq ?_)) ih
    funext k
    fin_cases k
    · change combineCoalitionAct i (a 0) (a 1) i = a 0
      simp [combineCoalitionAct]
    · funext j
      change combineCoalitionAct i (a 0) (a 1) j.1 = a 1 j
      simp [combineCoalitionAct, j.2]

/-- Map a coalition action distribution in `coalitionGame G i` to a single-player distribution
of `otherPlayer i` in `G`. -/
def oppStratOfCoalition (i : Fin 2) (σ₁ : Strategy (coalitionGameAct A i) 1) :
    Strategy A (otherPlayer i) :=
  fun h s => (σ₁ (toCoalitionHist i h) s).map (fun a_opp => a_opp ⟨otherPlayer i, otherPlayer_ne i⟩)

/-- Embed a player-`i` strategy `τ` of `G` into Player `0` of `coalitionGame G i`. -/
def strat0OfPlayer (i : Fin 2) (τ : Strategy A i) : Strategy (coalitionGameAct A i) 0 :=
  fun h s => τ (fromCoalitionHist i h) s

lemma expect_jointLaw_twoPlayer_coalition (i : Fin 2)
    (σ : Profile A) (σ₁ : Strategy (coalitionGameAct A i) 1)
    (h : History A) (s : S)
    (hOpp : σ (otherPlayer i) = oppStratOfCoalition i σ₁)
    (f : JointAction A s → ℝ) :
    (jointLaw σ h s).expect f =
      (jointLaw (twoPlayerProfile (strat0OfPlayer i (σ i)) σ₁) (toCoalitionHist i h) s).expect
        (fun a => f (combineCoalitionAct i (a 0) (a 1))) := by
  let e_opp : A s (otherPlayer i) ≃ CoalitionAct A s i :=
    { toFun := fun b j => (otherPlayer_eq_of_ne j.2).symm ▸ b
      invFun := fun a_opp => a_opp ⟨otherPlayer i, otherPlayer_ne i⟩
      left_inv := fun b => rfl
      right_inv := fun a_opp => by
        funext j
        rcases j with ⟨j, hj⟩
        have hjeq : j = otherPlayer i := otherPlayer_eq_of_ne hj
        subst hjeq
        rfl }
  have hcomb : ∀ (a_i : A s i) (a_opp : CoalitionAct A s i),
      combineCoalitionAct i a_i a_opp =
        fun j => if h : j = i then h ▸ a_i else a_opp ⟨j, h⟩ := fun _ _ => rfl
  -- Expand LHS via `(i, otherPlayer i)` and RHS via `expect_jointLaw_twoPlayer`.
  rw [expect_jointLaw_twoPlayer]
  simp only [strat0OfPlayer, fromCoalitionHist_toCoalitionHist]
  have htwo : ∀ (a₀ : A s i) (a₁ : CoalitionAct A s i),
      f (combineCoalitionAct i (twoAct (A := coalitionGameAct A i) a₀ a₁ 0)
        (twoAct (A := coalitionGameAct A i) a₀ a₁ 1)) =
        f (combineCoalitionAct i a₀ a₁) := fun _ _ => rfl
  simp_rw [htwo]
  rw [← expect_comm_matrix
    (B := fun (a₀ : A s i) (a₁ : CoalitionAct A s i) => f (combineCoalitionAct i a₀ a₁))
    (σ i h s) (σ₁ (toCoalitionHist i h) s)]
  let e_joint : (A s i × A s (otherPlayer i)) ≃ JointAction A s :=
    { toFun := fun p => combineCoalitionAct i p.1 (e_opp p.2)
      invFun := fun a => (a i, a (otherPlayer i))
      left_inv := fun ⟨b₀, b₁⟩ => by
        ext
        · simp [combineCoalitionAct]
        · change combineCoalitionAct i b₀ (e_opp b₁) (otherPlayer i) = b₁
          simp [combineCoalitionAct, otherPlayer_ne i, e_opp]
      right_inv := fun a => by
        funext j
        by_cases hj : j = i
        · subst hj; simp [combineCoalitionAct]
        · have hjeq : j = otherPlayer i := otherPlayer_eq_of_ne hj
          subst hjeq
          simp [combineCoalitionAct, otherPlayer_ne i, e_opp] }
  unfold FinDist.expect jointLaw FinDist.productD
  dsimp only
  have hlhs_comp := Equiv.sum_comp e_joint (fun a : JointAction A s =>
    (∏ j : Fin 2, (σ j h s).pmf (a j)) * f a)
  rw [← hlhs_comp]
  rw [Fintype.sum_prod_type (f := fun p : A s i × A s (otherPlayer i) =>
    (∏ j : Fin 2, (σ j h s).pmf (e_joint p j)) * f (e_joint p))]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  have hlhs_prod : ∀ b₁ : A s (otherPlayer i),
      (∏ j : Fin 2, (σ j h s).pmf (e_joint (b₀, b₁) j)) =
        (σ i h s).pmf b₀ * (σ (otherPlayer i) h s).pmf b₁ := by
    intro b₁
    have hpair : (Finset.univ : Finset (Fin 2)) = {i, otherPlayer i} := by
      ext j; fin_cases i <;> fin_cases j <;> simp [otherPlayer]
    rw [hpair, Finset.prod_pair (otherPlayer_ne i).symm]
    have h1 : e_joint (b₀, b₁) i = b₀ := by simp [e_joint, combineCoalitionAct]
    have h2 : e_joint (b₀, b₁) (otherPlayer i) = b₁ := by
      simp [e_joint, combineCoalitionAct, otherPlayer_ne i, e_opp]
    rw [h1, h2]
  simp_rw [hlhs_prod, mul_assoc, ← Finset.mul_sum]
  congr 1
  -- Match the inner sum over `A s (otherPlayer i)` against `σ₁` via `e_opp`!
  rw [hOpp]
  change (∑ b₁ : A s (otherPlayer i),
      ((σ₁ (toCoalitionHist i h) s).map e_opp.symm).pmf b₁ *
        f (combineCoalitionAct i b₀ (e_opp b₁))) =
    ∑ a_opp : CoalitionAct A s i,
      (σ₁ (toCoalitionHist i h) s).pmf a_opp * f (combineCoalitionAct i b₀ a_opp)
  have hmap := FinDist.expect_map (σ₁ (toCoalitionHist i h) s) e_opp.symm
    (fun b₁ => f (combineCoalitionAct i b₀ (e_opp b₁)))
  unfold FinDist.expect at hmap
  rw [hmap]
  refine Finset.sum_congr rfl fun a_opp _ => ?_
  dsimp only
  rw [e_opp.apply_symm_apply]

lemma stage_twoPlayer_coalition_eq (G : Game (I := Fin 2) (S := S) A) (i : Fin 2)
    (σ : Profile A) (σ₁ : Strategy (coalitionGameAct A i) 1)
    (hOpp : σ (otherPlayer i) = oppStratOfCoalition i σ₁) :
    ∀ (t : ℕ) (h : History A) (s : S),
      G.stage σ i t h s =
        (coalitionGame G i).stage
          (twoPlayerProfile (strat0OfPlayer i (σ i)) σ₁) 0 t (toCoalitionHist i h) s
  | 0, h, s => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer_coalition i σ σ₁ h s hOpp]
    refine FinDist.expect_congr _ fun a => ?_
    simp [coalitionGame]
  | t + 1, h, s => by
    unfold Game.stage
    rw [expect_jointLaw_twoPlayer_coalition i σ σ₁ h s hOpp]
    refine FinDist.expect_congr _ fun a => ?_
    have htr : (coalitionGame G i).transition s a =
        G.transition s (combineCoalitionAct i (a 0) (a 1)) := rfl
    rw [htr]
    refine FinDist.expect_congr _ fun s' => ?_
    have hcons : toCoalitionHist i (⟨s, combineCoalitionAct i (a 0) (a 1)⟩ :: h) =
        ⟨s, a⟩ :: toCoalitionHist i h := by
      simp only [toCoalitionHist, List.map_cons]
      refine congrArg (· :: toCoalitionHist i h) (Sigma.ext rfl (heq_of_eq ?_))
      funext k
      fin_cases k
      · simp [twoAct, combineCoalitionAct]
      · funext j
        simp [twoAct, combineCoalitionAct, j.2]
    rw [← hcons]
    exact stage_twoPlayer_coalition_eq G i σ σ₁ hOpp t
      (⟨s, combineCoalitionAct i (a 0) (a 1)⟩ :: h) s'

/-- **Universal Two-Player Mertens--Neyman Punishment Enforceability:**
In every finite 2-player stochastic game `G` on an arbitrary state graph, each player `i`
can be uniformly punished down to their exact Mertens--Neyman minmax `vMinmax s i`. -/
theorem canUniformlyPunish_twoPlayer_minmax (G : Game (I := Fin 2) (S := S) A)
    {vMinmax : S → Fin 2 → ℝ} (hv : IsCorrelatedMinmax G vMinmax) (i : Fin 2) :
    CanUniformlyPunish G i (fun s => vMinmax s i) := by
  intro ε hε
  obtain ⟨_, σ₁, N, _, hN, _, _, havg, _⟩ := hv i ε hε
  let pun_i : Profile A := fun j =>
    if hj : j = otherPlayer i then hj ▸ oppStratOfCoalition i σ₁
    else fun _ s => FinDist.pure (Classical.arbitrary (A s j))
  refine ⟨pun_i, N, hN, fun s m hm τ => ?_⟩
  have hOpp : (Function.update pun_i i τ) (otherPlayer i) = oppStratOfCoalition i σ₁ := by
    rw [Function.update_of_ne (otherPlayer_ne i)]
    simp [pun_i]
  have hstream : G.stream s (Function.update pun_i i τ) i =
      (coalitionGame G i).stream s
        (twoPlayerProfile (strat0OfPlayer i τ) σ₁) 0 := by
    funext t
    have hst := stage_twoPlayer_coalition_eq G i (Function.update pun_i i τ) σ₁ hOpp t [] s
    rw [Function.update_self] at hst
    exact hst
  rw [hstream]
  exact (havg m hm).2 s (strat0OfPlayer i τ)

/-- **Universal Two-Player Grim-Trigger Uniform Equilibrium & Correlated Equilibrium Theorem:**
On any finite 2-player stochastic game `G` (arbitrary non-absorbing state graph), let
`vMinmax` be its unique Mertens--Neyman minmax vector (`existsUnique_correlatedMinmax`).
Every pure play plan `π` delivering uniform limit `v` that is one-step individually rational
against `vMinmax` yields BOTH `G.IsUniformEquilibriumPayoff v` and
`IsUniformCorrelatedEquilibriumPayoff G v`. -/
theorem exists_uniformCorrelatedEquilibrium_twoPlayer_of_irPurePlan
    (G : Game (I := Fin 2) (S := S) A)
    {vMinmax : S → Fin 2 → ℝ} (hv : IsCorrelatedMinmax G vMinmax)
    (π : PurePlan A) (v : S → Fin 2 → ℝ)
    (hPlay : IsUniformPurePlan G π v)
    (hIR : IsOneStepIR G π v vMinmax) :
    G.IsUniformEquilibriumPayoff v ∧ IsUniformCorrelatedEquilibriumPayoff G v := by
  have hEq : G.IsUniformEquilibriumPayoff v :=
    grimTrigger_isUniformEquilibriumPayoff G π v vMinmax hPlay
      (fun i => canUniformlyPunish_twoPlayer_minmax G hv i) hIR
  exact ⟨hEq, isUniformCorrelatedEquilibriumPayoff_of_isUniformEquilibriumPayoff G hEq⟩

end TwoPlayerPunishment

end Uniform.Phase11.GrimTriggerCE
