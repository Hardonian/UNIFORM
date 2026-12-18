/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Mathlib.Data.Rat.Defs

/-!
# Three-Player Mesh Quitting Game Certificate

Concrete rational regret certificate for `examples/three_player_mesh.json`.
-/

@[expose] public section

namespace Uniform.ThreePlayerMesh

/-- Number of players in the three-player mesh game. -/
def numPlayers : Nat := 3

/-- Continuation payoff vector when all three players continue. -/
def continuationPayoff : List ℚ := [0, 0, 0]

/-- Reported maximum unilateral deviation regret. -/
def maximumRegret : ℚ := 0

/-- Phase 0 expected payoffs. -/
def phase0Values : List ℚ := [-1, 0, 2]

/-- Phase 0 best unilateral deviation payoffs. -/
def phase0BestDeviations : List ℚ := [-1, 0, 2]

/-- Phase 0 unilateral deviation regrets. -/
def phase0Regrets : List ℚ := [0, 0, 0]

/-- The reported maximum regret is nonpositive. -/
theorem certificate_regret_bound :
    maximumRegret ≤ (0 : ℚ) := by
  unfold maximumRegret
  decide

end Uniform.ThreePlayerMesh
