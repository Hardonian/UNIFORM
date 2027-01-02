/-
Copyright (c) 2027 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module
public import Mathlib.Algebra.MvPolynomial.Monad
public import Uniform.Phase11.SemialgCurve

/-! # Fractional remainder for discounted coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
open Filter Topology Uniform.MathEconLib991 Uniform.Cardozo
open Uniform.Phase10.MertensNeyman1981 Uniform.Phase11.MatrixMinmax
namespace Uniform.Phase11.SemialgCurve

private lemma translateGraph (c : ℝ) {B : Set (Fin 2 → ℝ)} (h : IsSemialg B) :
    IsSemialg {z : Fin 2 → ℝ | pairVec (z 0) (z 1 + c) ∈ B} := by
  induction h with
  | polyPos p =>
    let q : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      fun i => if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 + MvPolynomial.C c
    convert IsSemialg.polyPos (MvPolynomial.bind₁ q p) using 1
    ext z
    have he : MvPolynomial.eval z (MvPolynomial.bind₁ q p) =
        MvPolynomial.eval (pairVec (z 0) (z 1 + c)) p := by
      change MvPolynomial.eval₂Hom (RingHom.id ℝ) z _ = _
      rw [MvPolynomial.eval₂Hom_bind₁]
      change MvPolynomial.eval (fun i => MvPolynomial.eval z (q i)) p = _
      congr 2
      funext i
      fin_cases i <;> simp [q]
    simp [he]
  | inter _ _ h₁ h₂ => exact h₁.inter h₂
  | compl _ h₁ => exact h₁.compl

/-- Constant term with a fractional-power error bound for each discounted coordinate. -/
theorem discountedRemainder {S : Type} [Fintype S] [DecidableEq S]
    {A : S → Fin 2 → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
    (G : Game A) :
    ∃ v : S → ℝ, ∀ s, Tendsto (fun l => vLamReal G l s) (𝓝[>] 0) (𝓝 (v s)) ∧
      ∃ (k : ℕ) (C d : ℝ), 1 ≤ k ∧ 0 < C ∧ 0 < d ∧
        ∀ l ∈ Set.Ioo 0 d, |vLamReal G l s - v s| ≤ C * l ^ (1 / (k : ℝ)) := by
  obtain ⟨v, _, _, _, _, _, _, _, _, ht, _⟩ := exists_vLam_limit_and_variation G
  refine ⟨v, fun s => ⟨ht s, ?_⟩⟩
  let g := fun l => vLamReal G l s - v s
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using (ht s).sub_const (v s)
  have h : IsSemialg {z : Fin 2 → ℝ | 0 < z 0 ∧ z 0 < 1 ∧ z 1 = g (z 0)} := by
    simpa [g, eq_sub_iff_add_eq] using translateGraph (v s) (isSemialg_vLamReal_graph G s)
  obtain ⟨P, d, hd, _, hp, hz⟩ := semialg_curve_exists_poly zero_lt_one h
  have hn : P ≠ 0 := by
    intro he
    simp [he] at hp
  obtain ⟨k, C, b, hk, hc, hb, _, he⟩ := semialg_vanishing_rpow_bound hd hg hn hz
  exact ⟨k, C, b, hk, hc, hb, he⟩

end Uniform.Phase11.SemialgCurve
