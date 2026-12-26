/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Five
public import Uniform.Frontier.CardozoSPE.Reductions

/-!
# UNPROVED cases for subgame perfection in quitting games

The three original statements are in `CardozoSPE.Model`. The first and third
reduce to the two existence problems below via `four_iff_residual` and
`solo_iff_residual`. The original second statement is false by
`not_five_player_stationary`. The third problem below concerns the contingent
version (`contingent_five_of_exclusion`), preserving the original definitions.

Each message test requires exactly the placeholder diagnostic. No closed proof
imports these problems. Remove the corresponding test when closing a problem.
-/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

/-- warning: declaration uses `sorry` -/
#guard_msgs (warning) in
/-- OPEN. When every solo exit hurts a rival, construct a period and bound
deviations over arbitrarily many repetitions, with common evaluation thresholds. -/
theorem open_harmful_solo (I : Type) [Fintype I] [DecidableEq I] : SoloResidual I := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs (warning) in
/-- OPEN. For three or four players with opposing strict preferences and
no eligible harmless exit, construct the remaining periodic profiles. -/
theorem open_mixed_three_four (I : Type) [Fintype I] [DecidableEq I] : MixedResidual I := by
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs (warning) in
/-- OPEN. Exclude all behavioral profiles for the concrete Appendix C game
at some positive tolerance. The profitable deviation from the specific
two-date threat does not yield a uniform lower bound for other profiles. -/
theorem open_five_exclusion :
    ∃ ε : ℝ, 0 < ε ∧
      ¬ ∃ σ, IsUndiscountedSubgamePerfectEpsEq fiveGame.toStochasticGame ε σ := by
  sorry

end Uniform.Frontier.CardozoQuittingSPE2026
