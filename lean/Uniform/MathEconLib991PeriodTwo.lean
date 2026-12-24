/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991BellmanBridge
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

instance {I : Type} (s : QuittingState I) (i : I) : Nonempty (quittingAction s i) := by
  cases s with
  | none => exact ⟨false⟩
  | some _ => exact ⟨()⟩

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

/-! ## StochasticBellman.Model bridge regressions for the period-2 benchmark -/

/-- Phase-indexed `(gameState × Fin 2)` profile for the Solan--Vieille period-2 canary. -/
def svPhaseProfile : Game.PhaseProfile (@quittingAction Player) (Fin 2) :=
  Game.periodTwoPhaseProfile (fun j s => phase0Profile j [] s) (fun j s => phase1Profile j [] s)

/-- Opponents of player `i` in `periodTwoProfile` factor through `Game.periodTwoPhase`. -/
theorem periodTwoProfile_opponentsFactorThroughPhase (i : Player) :
    Game.OpponentsFactorThroughPhase periodTwoProfile i Game.periodTwoPhase
      (svPhaseProfile.opponents i) :=
  Game.periodTwoProfile_opponentsFactorThroughPhase phase0Profile phase1Profile i
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)

/-- One-player `StochasticBellman.Model` on `(QuittingState Player × Fin 2)` for
player `i` facing the fixed Solan--Vieille period-2 opponents. -/
def onePlayerMDP (i : Player) :
    StochasticBellman.Model (QuittingState Player × Fin 2)
      (Σ s : QuittingState Player, quittingAction s i) :=
  solanVieille2002.onePlayerMDP i Game.periodTwoStep (svPhaseProfile.opponents i)

/-- One-player `StochasticBellman.Model` for the `1/4`-rescaled Solan--Vieille game. -/
def onePlayerMDPScaled (i : Player) :
    StochasticBellman.Model (QuittingState Player × Fin 2)
      (Σ s : QuittingState Player, quittingAction s i) :=
  solanVieille2002Scaled.onePlayerMDP i Game.periodTwoStep (svPhaseProfile.opponents i)

/-- Action subtype adapter at the active state `(none, φ)`: legal menu subtype `≃ Bool`. -/
def activeMenuEquiv (i : Player) (φ : Fin 2) :
    (onePlayerMDP i).MenuAction (none, φ) ≃ Bool :=
  solanVieille2002.onePlayerMDPMenuEquiv i Game.periodTwoStep
    (svPhaseProfile.opponents i) (none, φ)

/-- Action subtype adapter at an absorbing state `(some b, φ)`: legal menu subtype `≃ Unit`. -/
def absorbingMenuEquiv (i : Player) (b : Player → Bool) (φ : Fin 2) :
    (onePlayerMDP i).MenuAction (some b, φ) ≃ Unit :=
  solanVieille2002.onePlayerMDPMenuEquiv i Game.periodTwoStep
    (svPhaseProfile.opponents i) (some b, φ)

@[simp]
lemma activeMenuEquiv_apply_symm (i : Player) (φ : Fin 2) (a : Bool) :
    activeMenuEquiv i φ ((activeMenuEquiv i φ).symm a) = a := rfl

lemma activeMenuEquiv_symm_apply (i : Player) (φ : Fin 2)
    (u : (onePlayerMDP i).MenuAction (none, φ)) :
    (activeMenuEquiv i φ).symm (activeMenuEquiv i φ u) = u :=
  (activeMenuEquiv i φ).symm_apply_apply u

@[simp]
lemma absorbingMenuEquiv_apply_symm (i : Player) (b : Player → Bool) (φ : Fin 2) :
    absorbingMenuEquiv i b φ ((absorbingMenuEquiv i b φ).symm ()) = () := rfl

/-- Regression: conditional immediate stage reward matches the `(s, φ)` MDP reward
for every public history `h`, state `s`, arbitrary history-dependent deviator `τ`,
and legal unilateral action `a`. -/
theorem periodTwo_cond_stage_reward_eq_mdp_reward (i : Player)
    (τ : Strategy (@quittingAction Player) i)
    (h : History (@quittingAction Player)) (s : QuittingState Player)
    {φ : Fin 2} (hφ : Game.periodTwoPhase h = φ) (a : quittingAction s i) :
    (Game.condJointLaw (Function.update periodTwoProfile i τ) i h s a).expect
        ((solanVieille2002.stageGame s).payoff i) =
      (onePlayerMDP i).reward (s, φ) ⟨s, a⟩ := by
  rw [← hφ]
  exact solanVieille2002.cond_stage_reward_eq_mdp_reward
    (stepPhase := Game.periodTwoStep) (periodTwoProfile_opponentsFactorThroughPhase i) τ h s a

/-- Regression: conditional next-state law projected to `(s', periodTwoPhase (⟨s, b⟩ :: h))`
matches the `(s, φ)` MDP transition kernel for every public history `h`, state `s`,
arbitrary history-dependent deviator `τ`, and legal unilateral action `a`. -/
theorem periodTwo_cond_nextStateLaw_eq_mdp_row (i : Player)
    (τ : Strategy (@quittingAction Player) i)
    (h : History (@quittingAction Player)) (s : QuittingState Player)
    {φ : Fin 2} (hφ : Game.periodTwoPhase h = φ) (a : quittingAction s i) :
    solanVieille2002.condNextStateLaw (Function.update periodTwoProfile i τ) i
        Game.periodTwoPhase h s a =
      (onePlayerMDP i).row (s, φ) ⟨s, a⟩ := by
  rw [← hφ]
  exact solanVieille2002.cond_nextStateLaw_eq_mdp_row
    Game.periodTwoPhase_cons (periodTwoProfile_opponentsFactorThroughPhase i) τ h s a

/-- Regression: immediate stage reward under any arbitrary history-dependent
behavioral deviator `τ` equals the `τ h s`-expectation of the MDP reward. -/
theorem periodTwo_stage_zero_update_eq_expect_mdp_reward (i : Player)
    (τ : Strategy (@quittingAction Player) i)
    (h : History (@quittingAction Player)) (s : QuittingState Player) :
    solanVieille2002.stage (Function.update periodTwoProfile i τ) i 0 h s =
      (τ h s).expect fun a =>
        (onePlayerMDP i).reward (s, Game.periodTwoPhase h) ⟨s, a⟩ :=
  solanVieille2002.stage_zero_update_eq_expect_mdp_reward
    (stepPhase := Game.periodTwoStep) (periodTwoProfile_opponentsFactorThroughPhase i) τ h s

/-- Regression: projected next-state law under any arbitrary history-dependent
behavioral deviator `τ` equals mixing the MDP kernel over `τ h s`. -/
theorem periodTwo_nextStateLaw_update_eq_bind_mdp_row (i : Player)
    (τ : Strategy (@quittingAction Player) i)
    (h : History (@quittingAction Player)) (s : QuittingState Player) :
    solanVieille2002.nextStateLaw (Function.update periodTwoProfile i τ)
        Game.periodTwoPhase h s =
      (τ h s).bind fun a =>
        (onePlayerMDP i).row (s, Game.periodTwoPhase h) ⟨s, a⟩ :=
  solanVieille2002.nextStateLaw_update_eq_bind_mdp_row
    Game.periodTwoPhase_cons (periodTwoProfile_opponentsFactorThroughPhase i) τ h s

/-- Regression: one-step normalized Bellman bound for any arbitrary
history-dependent deviator `τ` and `0 < l ≤ 1`, routed through `1 / l` scaling
to `StochasticBellman.bellman`. -/
theorem periodTwo_oneStep_normalized_le_bellman (i : Player)
    (τ : Strategy (@quittingAction Player) i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (v : QuittingState Player × Fin 2 → ℝ)
    (h : History (@quittingAction Player)) (s : QuittingState Player) :
    l * solanVieille2002.stage (Function.update periodTwoProfile i τ) i 0 h s +
      (1 - l) * (jointLaw (Function.update periodTwoProfile i τ) h s).expect (fun b =>
        (solanVieille2002.transition s b).expect fun s' =>
          v (s', Game.periodTwoPhase (⟨s, b⟩ :: h))) ≤
      l * StochasticBellman.bellman (onePlayerMDP i)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun x => (1 / l) * v x) (s, Game.periodTwoPhase h) :=
  solanVieille2002.oneStep_normalized_le_bellman
    Game.periodTwoPhase_cons (periodTwoProfile_opponentsFactorThroughPhase i)
    τ hl0 hl1 v h s

/-- Regression: infinite-horizon discounted Bellman bound on `solanVieille2002`
for any arbitrary history-dependent deviator `τ` and `0 < l ≤ 1`. -/
theorem periodTwo_discounted_le_of_bellman_superharmonic (i : Player)
    (τ : Strategy (@quittingAction Player) i) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    {v : QuittingState Player × Fin 2 → ℝ}
    (hSuper : ∀ x,
      l * StochasticBellman.bellman (onePlayerMDP i)
        (StochasticBellman.betaNNRealOfLambda l hl1)
        (fun y => (1 / l) * v y) x ≤ v x)
    (s : QuittingState Player) :
    discounted (solanVieille2002.stream s (Function.update periodTwoProfile i τ) i) l ≤
      v (s, 0) := by
  simpa [Game.periodTwoPhase_nil] using
    solanVieille2002.discounted_le_of_bellman_superharmonic
      Game.periodTwoPhase_cons (periodTwoProfile_opponentsFactorThroughPhase i)
      τ hl0 hl1 hSuper s

/-- Continue action at the active state, typed at `quittingAction none i`. -/
def stayAction (i : Player) : quittingAction none i := false

/-- Quit action at the active state, typed at `quittingAction none i`. -/
def quitAction (i : Player) : quittingAction none i := true

/-- Unique stay action at an absorbing state, typed at `quittingAction (some b) i`. -/
def absorbingAction (b : Player → Bool) (i : Player) : quittingAction (some b) i := ()

/-- Regression: at every absorbing state `(some b, φ)`, the MDP reward equals the
constant absorbing payoff `rawPayoffNat (maskNat b) i`. -/
theorem onePlayerMDP_absorbing_reward (i : Player) (b : Player → Bool) (φ : Fin 2) :
    (onePlayerMDP i).reward (some b, φ) ⟨some b, absorbingAction b i⟩ =
      (rawPayoffNat (maskNat b) i : ℝ) := by
  rw [onePlayerMDP, Game.onePlayerMDP_reward_mk]
  unfold Game.mdpReward
  have hconst : ∀ a : JointAction (@quittingAction Player) (some b),
      (solanVieille2002.stageGame (some b)).payoff i a =
        (rawPayoffNat (maskNat b) i : ℝ) := fun _ => rfl
  rw [FinDist.expect_congr _ hconst, FinDist.expect_const]

/-- Regression: at every absorbing state `(some b, φ)`, the MDP transition kernel
self-loops on `some b` while advancing the public phase via `Game.periodTwoStep`. -/
theorem onePlayerMDP_absorbing_row (i : Player) (b : Player → Bool) (φ : Fin 2) :
    (onePlayerMDP i).row (some b, φ) ⟨some b, absorbingAction b i⟩ =
      FinDist.pure (some b, Game.periodTwoStep φ) := by
  classical
  rw [onePlayerMDP, Game.onePlayerMDP_row_mk]
  unfold Game.mdpTransition
  ext y
  change (∑ a : JointAction (@quittingAction Player) (some b),
      (Game.mdpJointLaw (svPhaseProfile.opponents i) (some b) φ
        (absorbingAction b i)).pmf a *
      ((solanVieille2002.transition (some b) a).map
        fun s' => (s', Game.periodTwoStep φ)).pmf y) =
    (FinDist.pure (some b, Game.periodTwoStep φ)).pmf y
  have hrow : ∀ a : JointAction (@quittingAction Player) (some b),
      ((solanVieille2002.transition (some b) a).map
        fun s' => (s', Game.periodTwoStep φ)).pmf y =
      (FinDist.pure (some b, Game.periodTwoStep φ)).pmf y := by
    intro a
    have htr : solanVieille2002.transition (some b) a = FinDist.pure (some b) := by
      ext s
      change (quittingTransition (some b) a).pmf s = (FinDist.pure (some b)).pmf s
      simp [quittingTransition, FinDist.pure]
    rw [htr, FinDist.map_pure]
  simp_rw [hrow]
  rw [← Finset.sum_mul,
    (Game.mdpJointLaw (svPhaseProfile.opponents i) (some b) φ
      (absorbingAction b i)).sum_one, one_mul]

/-- Regression: when player `i` quits (`quitAction i`) at active state `(none, φ)`,
the MDP transition places zero mass on the next active state `(none, periodTwoStep φ)`. -/
theorem onePlayerMDP_active_quit_no_continue (i : Player) (φ : Fin 2) :
    ((onePlayerMDP i).row (none, φ) ⟨none, quitAction i⟩).pmf
        (none, Game.periodTwoStep φ) = 0 := by
  classical
  rw [onePlayerMDP, Game.onePlayerMDP_row_mk]
  unfold Game.mdpTransition
  change (∑ b : JointAction (@quittingAction Player) none,
      (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ (quitAction i)).pmf b *
      ((solanVieille2002.transition none b).map
        fun s' => (s', Game.periodTwoStep φ)).pmf (none, Game.periodTwoStep φ)) = 0
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hbi : b i = true
  · have hquit : ∃ j : Player, b j = true := ⟨i, hbi⟩
    let bVec : Player → Bool := fun j => b j
    have htr : solanVieille2002.transition none b = FinDist.pure (some bVec) := by
      ext s
      change (quittingTransition none b).pmf s = (FinDist.pure (some bVec)).pmf s
      unfold quittingTransition
      simp only [hquit, ↓reduceDIte, FinDist.pure]
      rfl
    rw [htr, FinDist.map_pure]
    simp [FinDist.pure]
  · have hpmf0 : (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ
        (quitAction i)).pmf b = 0 := by
      unfold Game.mdpJointLaw FinDist.productD
      dsimp only
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceDIte]
      change (FinDist.pure (quitAction i)).pmf (b i) = 0
      unfold FinDist.pure quitAction
      simp [hbi]
    rw [hpmf0, zero_mul]

/-- Regression: when player `i` continues (`stayAction i`) at active state `(none, φ)`,
the MDP probability of remaining active equals the product of opponents'
continuation probabilities `∏ j ≠ i, (1 - q_{φ, j})`. -/
theorem onePlayerMDP_active_continue_prob (i : Player) (φ : Fin 2) :
    ((onePlayerMDP i).row (none, φ) ⟨none, stayAction i⟩).pmf
        (none, Game.periodTwoStep φ) =
      ∏ j ∈ Finset.univ.erase i,
        (1 - ((if φ = 0 then phase0 j else phase1 j : ℚ) : ℝ)) := by
  classical
  rw [onePlayerMDP, Game.onePlayerMDP_row_mk]
  unfold Game.mdpTransition
  change (∑ b : JointAction (@quittingAction Player) none,
      (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ (stayAction i)).pmf b *
      ((solanVieille2002.transition none b).map
        fun s' => (s', Game.periodTwoStep φ)).pmf (none, Game.periodTwoStep φ)) = _
  let allCont : JointAction (@quittingAction Player) none := fun _ => false
  have hsum :
      (∑ b : JointAction (@quittingAction Player) none,
        (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ (stayAction i)).pmf b *
          ((solanVieille2002.transition none b).map
            fun s' => (s', Game.periodTwoStep φ)).pmf (none, Game.periodTwoStep φ)) =
      (Game.mdpJointLaw (svPhaseProfile.opponents i) none φ (stayAction i)).pmf allCont *
        ((solanVieille2002.transition none allCont).map
          fun s' => (s', Game.periodTwoStep φ)).pmf (none, Game.periodTwoStep φ) := by
    refine Finset.sum_eq_single allCont ?_ ?_
    · intro b _ hb
      have hquit : ∃ j : Player, b j = true := by
        by_contra hno
        apply hb
        funext j
        have hne : b j ≠ true := fun ht => hno ⟨j, ht⟩
        cases hbj : b j
        · rfl
        · exact absurd hbj hne
      let bVec : Player → Bool := fun j => b j
      have htr : solanVieille2002.transition none b = FinDist.pure (some bVec) := by
        ext s
        change (quittingTransition none b).pmf s = (FinDist.pure (some bVec)).pmf s
        unfold quittingTransition
        simp only [hquit, ↓reduceDIte, FinDist.pure]
        rfl
      rw [htr, FinDist.map_pure]
      simp [FinDist.pure]
    · intro hmem
      exact absurd (Finset.mem_univ allCont) hmem
  rw [hsum]
  have htrCont : solanVieille2002.transition none allCont = FinDist.pure none := by
    ext s
    change (quittingTransition none allCont).pmf s = _
    unfold quittingTransition
    simp [allCont, FinDist.pure]
  rw [htrCont, FinDist.map_pure]
  simp only [FinDist.pure, ↓reduceIte, mul_one]
  unfold Game.mdpJointLaw FinDist.productD
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hiTerm :
      (if hi : i = i then hi ▸ FinDist.pure (stayAction i)
        else svPhaseProfile.opponents i i hi none φ).pmf (allCont i) = 1 := by
    simp only [↓reduceDIte]
    unfold FinDist.pure stayAction allCont
    simp
    rfl
  rw [hiTerm, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [hne, ↓reduceDIte]
  unfold Game.PhaseProfile.opponents svPhaseProfile Game.periodTwoPhaseProfile
    phase0Profile phase1Profile quittingPhaseProfile boolFinDist
  split_ifs <;> rfl

/-- Regression: for every player `i : Fin 4`, the two-stage active continuation
product across phases `0` and `1` in `onePlayerMDP i` is exactly `27 / 64`,
matching the Phase 3 Bellman contraction modulus `ρ_dev = 27 / 64`. -/
theorem onePlayerMDP_two_step_survival_product (i : Player) :
    ((onePlayerMDP i).row (none, 0) ⟨none, stayAction i⟩).pmf (none, 1) *
      ((onePlayerMDP i).row (none, 1) ⟨none, stayAction i⟩).pmf (none, 0) =
      27 / 64 := by
  have hp0 : ((onePlayerMDP i).row (none, 0) ⟨none, stayAction i⟩).pmf (none, 1) =
      ∏ j ∈ Finset.univ.erase i, (1 - ((phase0 j : ℚ) : ℝ)) := by
    simpa [Game.periodTwoStep] using onePlayerMDP_active_continue_prob i 0
  have hp1 : ((onePlayerMDP i).row (none, 1) ⟨none, stayAction i⟩).pmf (none, 0) =
      ∏ j ∈ Finset.univ.erase i, (1 - ((phase1 j : ℚ) : ℝ)) := by
    simpa [Game.periodTwoStep] using onePlayerMDP_active_continue_prob i 1
  have herase : ∀ f : Player → ℝ,
      (∏ j ∈ Finset.univ.erase i, f j) = ∏ j : Player, if j = i then 1 else f j := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then 1 else f j)
      (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [hp0, hp1, herase, herase]
  fin_cases i <;>
    simp [Fin.prod_univ_four, phase0, phase1] <;>
    norm_num

/-- Regression: the `1/4`-rescaled Solan--Vieille MDP scales every reward by `1/4`. -/
theorem onePlayerMDPScaled_reward (i : Player) (x : QuittingState Player × Fin 2)
    (act : Σ s : QuittingState Player, quittingAction s i) :
    (onePlayerMDPScaled i).reward x act = (1 / 4 : ℝ) * (onePlayerMDP i).reward x act :=
  solanVieille2002.onePlayerMDP_scale_reward (1 / 4 : ℝ) i Game.periodTwoStep
    (svPhaseProfile.opponents i) x act

/-- Regression: the `1/4`-rescaled Solan--Vieille MDP preserves every transition row. -/
theorem onePlayerMDPScaled_row (i : Player) (x : QuittingState Player × Fin 2)
    (act : Σ s : QuittingState Player, quittingAction s i) :
    (onePlayerMDPScaled i).row x act = (onePlayerMDP i).row x act := rfl

end SolanVieille2002

end Uniform.MathEconLib991
