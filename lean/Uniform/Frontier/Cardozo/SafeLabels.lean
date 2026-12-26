/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Uniform.Frontier.Cardozo.ProtectedProduct

/-!
# The fixed list of safe representatives (Cardozo, Section 5)

Enumerate pure vertices and lines through pure backgrounds. A line's choice
depends only on its opponents. A target with a second controller is discarded.
-/

@[expose] public noncomputable section
open Finset Uniform.MathEconLib991
namespace Uniform.Frontier.Cardozo

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s₀ : S} {ℓ : I → ℝ}

/-- Pick a split once per background. If no safe split exists, the fallback
will be removed by the safety filter. -/
def lineSplit (G : Game A) (s₀ : S) (ℓ : I → ℝ) (i : I) (v : MixedRow A s₀) :
    FinDist (A s₀ i) := by
  classical
  let P := fun t : FinDist (A s₀ i) => IsSafeProduct G s₀ (Function.update v i t) ∧
    (bestSoloReceiptLt G s₀ (Function.update v i t) i (ℓ i) →
      ProtectsPlayer G s₀ (Function.update v i t) ℓ i)
  exact if e : ∃ t, P t then e.choose else v i

theorem lineSplit_protects (hl : HasLimitingMinmax G s₀ ℓ) (i : I) (v : MixedRow A s₀)
    (hx : IsSafeProduct G s₀ (Function.update v i (lineSplit G s₀ ℓ i v))) :
    bestSoloReceiptLt G s₀ (Function.update v i (lineSplit G s₀ ℓ i v)) i (ℓ i) →
      ProtectsPlayer G s₀ (Function.update v i (lineSplit G s₀ ℓ i v)) ℓ i := by
  have he := exists_line_target hx hl i
  simp only [Function.update_idem] at he
  unfold lineSplit
  rw [dite_eq_left he]
  exact he.choose_spec.2

/-- `none` designates a vertex. For a line erase the owner's action before
choosing the split, so different enumerations of one background agree. -/
def representative (G : Game A) (s₀ : S) (ℓ : I → ℝ)
    (b : JointAction A s₀) (owner : Option I) : MixedRow A s₀ := by
  classical
  let v : MixedRow A s₀ := fun i => FinDist.pure (b i)
  match owner with
  | none => exact v
  | some i =>
    let w := Function.update v i (FinDist.pure (Classical.arbitrary (A s₀ i)))
    exact Function.update w i (lineSplit G s₀ ℓ i w)

/-- Enumerate the isolated vertices and the single-controller targets. -/
def safeLabels (G : Game A) (s₀ : S) (ℓ : I → ℝ) : Finset (MixedRow A s₀) := by
  classical
  let row (p : JointAction A s₀ × Option I) := representative G s₀ ℓ p.1 p.2
  exact (univ.filter fun p => IsSafeProduct G s₀ (row p) ∧
    ∀ i, IsController G s₀ (row p) i ↔ p.2 = some i).image row

/-- Every retained representative is protected at any threshold below minmax. -/
theorem safeLabels_protected (hl : HasLimitingMinmax G s₀ ℓ)
    {x : MixedRow A s₀} (hx : x ∈ safeLabels G s₀ ℓ) {h : ℝ} (hh : 0 < h) :
    IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) := by
  classical
  unfold safeLabels at hx
  obtain ⟨⟨b, o⟩, hb, rfl⟩ := mem_image.mp hx
  obtain ⟨hs, hc⟩ := (mem_filter.mp hb).2
  apply protected_of_controller_tests hs hl hh
  intro i hi hr
  have ho : o = some i := (hc i).mp hi
  subst o
  have hz : ℓ i - h / 4 ≤ ℓ i := by linarith
  have hrec : bestSoloReceiptLt G s₀ (representative G s₀ ℓ b (some i)) i (ℓ i) :=
    fun a ha => (soloScore_anti_z _ _ _ _ _ hz).trans_lt (hr a ha)
  let w : MixedRow A s₀ := Function.update (fun j => FinDist.pure (b j)) i
    (FinDist.pure (Classical.arbitrary (A s₀ i)))
  obtain ⟨hm, hp⟩ := lineSplit_protects hl i w hs hrec
  exact ⟨hz.trans hm, fun j hji c => (hp j hji c).trans
    (FinDist.expect_mono _ fun a => sub_le_sub_left
      (mul_le_mul_of_nonneg_left hz (exitProb_nonneg G s₀ a)) _)⟩

end Uniform.Frontier.Cardozo
