/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991
public import Uniform.Cardozo.AbsorbingModel
public import Uniform.CardozoSPE.Model
public import Uniform.CardozoSPE.Five
public import Uniform.MathEconLib991SolanVieille
public import Uniform.MathEconLib991PeriodTwo

import Uniform.CardozoAbsorbing2026
import Uniform.CardozoQuittingSPE2026
import Uniform.Cardozo.TwoAndThreePlayer

/-!
# Decoupled Audit & Statement Interface for UNIFORM

This module provides a single, lightweight inspection surface for external
researchers and downstream verification tools. It publicly imports only the
model and specification modules (`MathEconLib991`, `AbsorbingModel`,
`CardozoSPE.Model`, `CardozoSPE.Five`, `MathEconLib991SolanVieille`,
`MathEconLib991PeriodTwo`) while keeping the heavy proof-implementation modules
(`CardozoAbsorbing2026`, `CardozoQuittingSPE2026`, `TwoAndThreePlayer`, and all
supporting degree/circuit/monitoring engines) as private imports.

Every top-level theorem below re-exports the exact formal statement proved in
UNIFORM without exposing proof internals.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991
open Uniform.MathEconLib991.SolanVieille2002
open Uniform.CardozoAbsorbing2026
open Uniform.CardozoQuittingSPE2026

namespace Uniform.Audit.Interface

/-! ## Core Model & Specification Re-Exports -/

/-- Finite stochastic game with state-dependent action types `A`. -/
abbrev StochasticGame {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (A : S → I → Type) [∀ s i, Fintype (A s i)] := Game A

/-- Finite quitting game with exact rational continuation and exit payoffs. -/
abbrev FiniteQuittingGame (I : Type) [Fintype I] [DecidableEq I] := QuittingGame I

/-- Absorbing stochastic game predicate with unique live state `s₀`. -/
abbrev IsAbsorbing {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (s₀ : S) : Prop :=
  IsAbsorbingGame G s₀

/-- Uniform equilibrium payoff predicate (joint Cesàro and discounted delivery). -/
abbrev IsUniformEquilibrium {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (v : S → I → ℝ) : Prop :=
  G.IsUniformEquilibriumPayoff v

/-- Undiscounted subgame-perfect `ε`-equilibrium predicate across all histories and states. -/
abbrev IsUndiscountedSPE {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] (G : Game A) (ε : ℝ) (σ : Profile A) : Prop :=
  IsUndiscountedSubgamePerfectEpsEq G ε σ

/-- Period-`p` history-length behavioral profile predicate. -/
abbrev IsPeriodic {I S : Type} {A : S → I → Type} [∀ s i, Fintype (A s i)]
    (p : ℕ) (σ : Profile A) : Prop :=
  IsPeriodicProfile p σ

/-- Main `|I| ≤ 4` quitting-game periodic SPE existence statement (`arXiv:2612.27767v1`). -/
abbrev AtMostFourQuittingSPE (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  CardozoQuittingSPEAtMostFourStmt I

/-- Unanimous solo-quitting preference periodic SPE statement (`arXiv:2612.27767v1`). -/
abbrev SoloQuitPreferenceSPE (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  CardozoQuittingSPESoloQuitPreferenceStmt I

/-- Original stationary five-player counterexample formulation (refuted). -/
abbrev StationaryFiveCounterexample : Prop :=
  CardozoQuittingSPEFivePlayerCounterexampleStmt

/-- Contingent five-player separation statement (`arXiv:2612.27767v1`, §5). -/
abbrev ContingentFiveSeparation : Prop :=
  ContingentFiveStmt

/-- Four-player Solan--Vieille (2002/2003) quitting game. -/
abbrev SolanVieilleGame : QuittingGame (Fin 4) := solanVieilleQuittingGame

/-- Four-player Solan--Vieille (2002/2003) stochastic game embedding. -/
abbrev SolanVieilleStochasticGame : Game (@quittingAction (Fin 4)) := solanVieille2002

/-! ## Phase 5: Uniform Equilibrium in Finite Absorbing & Quitting Games (`arXiv:2612.27766v1`) -/

/-- Cardozo (2026), Theorem 1: every finite `n`-player absorbing game has a uniform
equilibrium payoff. -/
theorem absorbing_uniform_equilibrium
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v :=
  Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_absorbing_finite G s₀ hAbs

/-- Cardozo (2026), Corollary 1: every finite `n`-player quitting game has a uniform
equilibrium payoff. -/
theorem quitting_uniform_equilibrium
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v :=
  Uniform.CardozoAbsorbing2026.exists_uniform_equilibrium_quitting_finite Q

/-- Every finite absorbing game with at most one player admits a uniform equilibrium payoff. -/
theorem absorbing_uniform_equilibrium_card_le_one
    {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) (s₀ : S) (hAbs : IsAbsorbingGame G s₀) (hCard : Fintype.card I ≤ 1) :
    ∃ v : S → I → ℝ, G.IsUniformEquilibriumPayoff v :=
  Uniform.Cardozo.exists_uniform_equilibrium_absorbing_card_le_one G s₀ hAbs hCard

/-- Every finite quitting game with at most two players admits a uniform equilibrium payoff. -/
theorem quitting_uniform_equilibrium_card_le_two
    {I : Type} [Fintype I] [DecidableEq I] (Q : QuittingGame I) (hCard : Fintype.card I ≤ 2) :
    ∃ v : QuittingState I → I → ℝ, Q.toStochasticGame.IsUniformEquilibriumPayoff v :=
  Uniform.Cardozo.exists_uniform_equilibrium_quitting_card_le_two Q hCard

/-! ## Phase 6: Subgame-Perfect Equilibria in Finite Quitting Games (`arXiv:2612.27767v1`) -/

/-- Cardozo (2026, SPE), Main Theorem: every finite quitting game with at most four players
admits a periodic undiscounted subgame-perfect `ε`-equilibrium for every `ε > 0`. -/
theorem quitting_spe_at_most_four (I : Type) [Fintype I] [DecidableEq I] :
    CardozoQuittingSPEAtMostFourStmt I :=
  Uniform.CardozoQuittingSPE2026.at_most_four

/-- Cardozo (2026, SPE), Solo-Quitting Preference Theorem: for any finite player set `I`,
unanimous weak preference for solo quitting over continuation implies periodic SPE existence. -/
theorem quitting_spe_solo_preference (I : Type) [Fintype I] [DecidableEq I] :
    CardozoQuittingSPESoloQuitPreferenceStmt I :=
  Uniform.CardozoQuittingSPE2026.solo_preference

/-- Cardozo (2026, SPE), Behavioral Exclusion: the concrete five-player game `fiveGame` admits
no undiscounted subgame-perfect `ε`-equilibrium at `ε = 1 / (6 * 10 ^ 30)`. -/
theorem quitting_spe_five_behavioral_exclusion :
    ¬ ∃ σ : Profile (@quittingAction (Fin 5)),
      IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame (1 / (6 * 10 ^ 30)) σ :=
  Uniform.CardozoQuittingSPE2026.five_behavioral

/-- Existential form of the five-player behavioral SPE exclusion. -/
theorem quitting_spe_five_exclusion_exists :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ ∃ σ : Profile (@quittingAction (Fin 5)),
        IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame ε σ :=
  Uniform.CardozoQuittingSPE2026.open_five_exclusion

/-- Refutation of the stationary five-player counterexample formulation. -/
theorem quitting_spe_not_five_stationary :
    ¬ CardozoQuittingSPEFivePlayerCounterexampleStmt :=
  Uniform.CardozoQuittingSPE2026.not_five_player_stationary

/-- Contingent five-player separation combining pure initial schedule with behavioral exclusion. -/
theorem quitting_spe_contingent_five :
    ContingentFiveStmt :=
  Uniform.CardozoQuittingSPE2026.contingent_five

/-! ## Solan--Vieille (2002/2003) Four-Player Quitting Witness -/

/-- The Solan--Vieille (2002/2003) stochastic game is an absorbing game at live state `none`. -/
theorem solan_vieille_is_absorbing :
    IsAbsorbingGame solanVieille2002 none :=
  Uniform.Cardozo.solanVieille2002_isAbsorbingGame

/-- Exact raw period-2 maximum regret for the `(1/4, 1/4)` witness is `128 / 6475`. -/
theorem solan_vieille_raw_regret_eq :
    maxRegret rawPayoff = 128 / 6475 :=
  solanVieille2002RegretMax

/-- Exact `1/4`-rescaled period-2 maximum regret for the `(1/4, 1/4)` witness is `32 / 6475`. -/
theorem solan_vieille_rescaled_regret_eq :
    maxRegret rescaledPayoff = 32 / 6475 :=
  solanVieille2002RegretMaxRescaled

/-- For every `ε > 128 / 6475`, the Solan--Vieille `(1/4, 1/4)` period-2 profile delivers
discounted `ε`-equilibrium across all 17 states and all arbitrary history-dependent deviations. -/
theorem solan_vieille_delivers_discounted {ε : ℝ} (hε : (128 / 6475 : ℝ) < ε) :
    ∃ (v : QuittingState Player → Player → ℝ) (l₀ : ℝ), 0 < l₀ ∧ l₀ < 1 ∧
      ∀ l : ℝ, 0 < l → l ≤ l₀ →
        solanVieille2002.Delivers (fun x => discounted x l) v ε periodTwoProfile := by
  obtain ⟨l₀, hl0, hl1, hdel⟩ :=
    Uniform.Cardozo.solanVieille2002_delivers_discounted_of_gt_regret hε
  exact ⟨Uniform.Cardozo.svTargetPayoff, l₀, hl0, hl1, hdel⟩

end Uniform.Audit.Interface
