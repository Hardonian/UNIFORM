/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Threat

/-! # The five-player threat -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

/-- Cardozo, Appendix C.2. Bits zero through three encode players 1 through 4.
The empty mask records perpetual play. -/
def withoutZero (a : Fin 5 → Bool) : Fin 5 → ℚ :=
  let k := (a 1).toNat + 2 * (a 2).toNat + 4 * (a 3).toNat + 8 * (a 4).toNat
  let c : ℚ := 1 - 10 ^ 6
  match k with
  | 0 => ![1, -1, -1, -1, -1]
  | 1 => ![1, 0, 1/4, -1, 2]
  | 2 => ![1, 4, 0, -1, -1]
  | 3 => ![1, 0, 1/4, -2, 1]
  | 4 => ![1, 2, -1, 0, 4]
  | 5 => ![1, 0, -3/4, 0, 6]
  | 6 => ![1, 6, -1, 0, 3]
  | 7 => ![1, 0, -3/4, 0, 5]
  | 8 => ![1, -1, 1/4, 4, 0]
  | 9 => ![1, 0, 1/2, 3, 0]
  | 10 => ![1, 3, 1/4, 3, 0]
  | 11 => ![1, 0, 1/2, 2, 0]
  | 12 => ![c, 1, -3/4, 8, 0]
  | 13 => ![c, 0, -1/2, 8, 0]
  | 14 => ![c, 5, -3/4, 8, 0]
  | _ => ![c, 0, -1/2, 8, 0]

/-- The five-player example at d = 1/200 and λ = 1. -/
def fiveGame : QuittingGame (Fin 5) where
  continuation := ![1, -1, -1, -1, -1]
  payoff a :=
    if !a 0 then withoutZero a
    else if !(a 1 || a 2 || a 3 || a 4) then ![0, 2, 201/200, 20, 2]
    else fun i => if i = 0 then withoutZero a 0 + 1/100
      else if a i then 1 else ![0, 2, 1, 20, 2] i

/-- Player 0 quits immediately. After unanimous waiting, players 3 and 4 quit. -/
def fivePlan : ℕ → Fin 5 → Bool
  | 0 => singleQuitAct 0
  | _ + 1 => pairQuitAct 3 4

theorem five_initial_dominance : TailDominance fiveGame fivePlan := by
  apply dominance_of_threat
  · exact ⟨0, by decide⟩
  · intro i b
    fin_cases i <;> cases b <;> decide +kernel

theorem five_pure_initial : PureInitialSchedule fiveGame fivePlan :=
  pure_initial_of_tail ⟨0, by decide⟩ five_initial_dominance

/-- The threat is not credible. Player 4 gains four by waiting at the next date. -/
theorem five_threat_gain :
    fiveGame.payoff (Function.update (fivePlan 1) 4 false) 4 -
      fiveGame.payoff (fivePlan 1) 4 = 4 := by decide +kernel

/-- The initial comparison allows pure, time-dependent play. -/
def ContingentFiveStmt : Prop :=
  ∃ (Q : QuittingGame (Fin 5)) (a : ℕ → Fin 5 → Bool) (ε : ℝ),
    0 < ε ∧ PureInitialSchedule Q a ∧
    ¬ ∃ σ, IsUndiscountedSubgamePerfectEpsEq Q.toStochasticGame ε σ

theorem contingent_five_of_exclusion {ε : ℝ} (he : 0 < ε)
    (hn : ¬ ∃ σ, IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame ε σ) :
    ContingentFiveStmt :=
  ⟨fiveGame, fivePlan, ε, he, five_pure_initial, hn⟩

end Uniform.Frontier.CardozoQuittingSPE2026
