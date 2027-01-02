module
public import Uniform.Phase11.Signal

/-! # Constant-rate Poisson uniformization -/

@[expose] public noncomputable section
set_option autoImplicit false
open Uniform.MathEconLib991
namespace Uniform.Phase12

/-- At a fixed action the normalized generator equation is the discrete Bellman
equation with stage weight β/(β+q), including jumps back to the current state. -/
theorem clockBellman {I S : Type} [Fintype S] {A : S → I → Type}
    (G : Game A) (i : I) (s : S) (a : JointAction A s) (v : S → ℝ)
    {β q : ℝ} (hb : 0 < β) (hq : 0 < q) :
    β * v s = β * (G.stageGame s).payoff i a +
        q * ((G.transition s a).expect v - v s) ↔
      v s = β / (β + q) * (G.stageGame s).payoff i a +
        (1 - β / (β + q)) * (G.transition s a).expect v := by
  have hn : β + q ≠ 0 := by positivity
  field_simp
  constructor <;> intro h <;> linarith

end Uniform.Phase12
