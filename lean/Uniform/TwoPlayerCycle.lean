/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Data.Rat.Defs

/-!
# Two-Player Cycle Quitting Game Certificate

Concrete rational regret certificate for `examples/two_player_cycle.json`.
-/

@[expose] public section

namespace Uniform.TwoPlayerCycle

/-- Number of players in the two-player cycle game. -/
def numPlayers : Nat := 2

/-- Continuation payoff vector when both players continue. -/
def continuationPayoff : List ℚ := [0, 0]

/-- Reported maximum unilateral deviation regret. -/
def maximumRegret : ℚ := 0

/-- Phase 0 expected payoffs. -/
def phase0Values : List ℚ := [-1, -1]

/-- Phase 0 best unilateral deviation payoffs. -/
def phase0BestDeviations : List ℚ := [-1, -1]

/-- Phase 0 unilateral deviation regrets. -/
def phase0Regrets : List ℚ := [0, 0]

/-- The reported maximum regret is nonpositive. -/
theorem certificate_regret_bound :
    maximumRegret ≤ (0 : ℚ) := by
  unfold maximumRegret
  decide

end Uniform.TwoPlayerCycle
