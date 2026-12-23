/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.MathEconLib991Core

/-!
# Minimal three-rule Brouwer degree interface

The three core degree rules on the finite-dimensional model space `Fin n → ℝ`:

1. normalization (`deg (x - y) Ω = 1` when `y ∈ Ω`),
2. additivity on disjoint open subsets,
3. homotopy invariance (recorded together with its zero-free consequence).

The existence corollary `deg f Ω ≠ 0 → ∃ x ∈ Ω, f x = 0` follows directly, and the
empty-set normalization `deg f ∅ = 0` is derived from additivity with empty sets.
-/

@[expose] public noncomputable section

namespace Uniform.MathEconLib991

/-- Finite-dimensional model space `Fin n → ℝ`. -/
abbrev EuclideanSpace (n : ℕ) := Fin n → ℝ

/-- Minimal degree interface with exactly three axiom fields. -/
structure DegreeInterface (n : ℕ) where
  /-- Degree functional on continuous self-maps and open subsets. -/
  deg : ((EuclideanSpace n → EuclideanSpace n) → Set (EuclideanSpace n) → ℝ)
  /-- Normalization: the translated identity `x ↦ x - y` has degree one on any
  open set containing `y`. -/
  normalization : ∀ (y : EuclideanSpace n) (Ω : Set (EuclideanSpace n)), y ∈ Ω →
    deg (fun x => x - y) Ω = 1
  /-- Additivity on disjoint open subsets. -/
  additivity : ∀ (f : EuclideanSpace n → EuclideanSpace n)
    {Ω₁ Ω₂ : Set (EuclideanSpace n)}, IsOpen Ω₁ → IsOpen Ω₂ → Disjoint Ω₁ Ω₂ →
    deg f (Ω₁ ∪ Ω₂) = deg f Ω₁ + deg f Ω₂
  /-- Homotopy invariance in zero-avoiding form: homotopic zero-free maps have equal
  degree, and a zero-free map has degree zero. -/
  homotopy_invariance :
    (∀ (f g : EuclideanSpace n → EuclideanSpace n) (Ω : Set (EuclideanSpace n)),
      IsOpen Ω → Continuous f → Continuous g →
      (∃ H : ℝ → EuclideanSpace n → EuclideanSpace n,
        Continuous (fun p : ℝ × EuclideanSpace n => H p.1 p.2) ∧
        (∀ x, H 0 x = f x) ∧ (∀ x, H 1 x = g x) ∧
        (∀ t x, x ∈ Ω → H t x ≠ 0)) →
      deg f Ω = deg g Ω)
    ∧
    (∀ (f : EuclideanSpace n → EuclideanSpace n) (Ω : Set (EuclideanSpace n)),
      IsOpen Ω → Continuous f → (∀ x ∈ Ω, f x ≠ 0) → deg f Ω = 0)

namespace DegreeInterface

variable {n : ℕ}

lemma deg_empty (D : DegreeInterface n) (f : EuclideanSpace n → EuclideanSpace n) :
    D.deg f ∅ = 0 := by
  have h := D.additivity f (Ω₁ := ∅) (Ω₂ := ∅) isOpen_empty isOpen_empty
    (by simp)
  simp only [Set.empty_union] at h
  linarith

/-- Existence corollary for the minimal degree interface: nonzero degree forces a zero
inside the open set. -/
theorem exists_zero_of_deg_ne_zero (D : DegreeInterface n)
    {f : EuclideanSpace n → EuclideanSpace n} {Ω : Set (EuclideanSpace n)}
    (hopen : IsOpen Ω) (hf : Continuous f) (hne : D.deg f Ω ≠ 0) :
    ∃ x ∈ Ω, f x = 0 := by
  by_contra hno
  push_neg at hno
  exact hne (D.homotopy_invariance.2 f Ω hopen hf hno)

/-- Nonzero degree implies the domain is nonempty. -/
theorem nonempty_of_deg_ne_zero (D : DegreeInterface n)
    {f : EuclideanSpace n → EuclideanSpace n} {Ω : Set (EuclideanSpace n)}
    (hopen : IsOpen Ω) (hf : Continuous f) (hne : D.deg f Ω ≠ 0) :
    Ω.Nonempty := by
  obtain ⟨x, hx, -⟩ := D.exists_zero_of_deg_ne_zero hopen hf hne
  exact ⟨x, hx⟩

end DegreeInterface

end Uniform.MathEconLib991
