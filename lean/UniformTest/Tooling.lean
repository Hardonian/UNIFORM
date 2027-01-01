import Uniform.Phase11.AutonomousDevice
import Uniform.MathEconLib991UG2Bridge

/-! Finite game constructors and nontriviality regressions. -/

open Uniform.MathEconLib991
open Uniform.Phase11.CorrelatedMinmax Uniform.Phase11.MatrixMinmax
open Uniform.Phase11.AutonomousDevice Uniform.Phase10.SolanVieille2002CE
noncomputable section

namespace UniformTest.Tooling

macro "uniform_reduce" : tactic =>
  `(tactic| simp [FinDist.expect_pure, FinDist.productD_pure, Function.update,
    twoAct_zero, twoAct_one, combineCoalitionAct] <;> first | norm_num | omega | grind)

variable {I S : Type} [DecidableEq I] {A : S → I → Type}

@[simp] theorem coalition_self (i : I) {s : S} (a : A s i) (b : CoalitionAct A s i) :
    combineCoalitionAct i a b i = a := by
  simp [combineCoalitionAct]

example (x : Fin 2 → Bool) (f : (Fin 2 → Bool) → ℝ) :
    FinDist.expect (FinDist.productD (fun i => FinDist.pure (x i))) f = f x := by
  simp [FinDist.productD_pure]

-- Tabulate deterministic transitions and stage rewards over finite indices.
macro "uniform_game " name:ident " states " n:num " actions " m:num
    " next " step:term " rewards " pay:term : command =>
  `(noncomputable def $name : Game (I := Fin 2) (S := Fin $n) (fun _ _ => Fin $m) where
      transition s a := FinDist.pure (($step) s a)
      stageGame s := ⟨fun i a => ($pay) s i a⟩)

uniform_game matching states 1 actions 2 next (fun s _ => s)
  rewards (fun _ i a => if a 0 = a 1 then (i.val : ℝ) else 1)
uniform_game switching states 2 actions 2 next (fun _ a => a 0)
  rewards (fun s _ _ => (s.val : ℝ))

example : 0 ≤ matching.payoffBound := matching.payoffBound_nonneg
example : 0 ≤ switching.payoffBound := switching.payoffBound_nonneg

open Uniform.Phase10.MertensNeyman1981

run_cmd do
  for name in [``p4TwoStateGame_isUniformCorrelatedEquilibriumPayoff,
      ``public_vs_private_correlated_minmax_strict_gap] do
    let .thmInfo info ← Lean.getConstInfo name | throwError "expected a theorem"
    if info.type.isConstOf ``True then throwError "trivial theorem"

example : p4PayoffRat 0 0 (fun _ => 0) ≠ p4PayoffRat 1 0 (fun _ => 0) := by
  norm_num [p4PayoffRat]

example : Nonempty (CorrelationDevice (I := Fin 2) (S := Fin 2) (fun _ _ => Fin 2)) :=
  ⟨CorrelationDevice.ofProfile (fun _ _ _ => FinDist.pure 0)⟩
example : (threePlayerMinmaxGapGame.stageGame ()).payoff 0 (fun _ => true) ≠
    (threePlayerMinmaxGapGame.stageGame ()).payoff 0 (fun i => i != 0) := by
  norm_num [threePlayerMinmaxGapGame]

end UniformTest.Tooling
