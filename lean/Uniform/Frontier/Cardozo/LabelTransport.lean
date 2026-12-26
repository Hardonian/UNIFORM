/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Uniform.Frontier.Cardozo.ProtectedProduct

/-!
# Persistence of strict labels

The first-loss argument of Section 8 uses compactness to make descent through
sublevel components well founded. The local comparison at a separating boundary
is a separate input. In particular, a count at one minimum alone is insufficient.
-/

@[expose] public noncomputable section
open Finset Uniform.MathEconLib991
namespace Uniform.Frontier.Cardozo

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Set X} {L : X → ℝ}

omit [NormedSpace ℝ X] in
/-- A price sublevel component with a specified minimizer. -/
def MinComponent (P : Set X) (L : X → ℝ) (V : Set X) (v : X) : Prop :=
  v ∈ V ∧ V ⊆ P ∧ (∀ z ∈ V, L v ≤ L z) ∧
    ∃ a : ℝ, V = connectedComponentIn {z | z ∈ P ∧ L z < a} v

omit [NormedSpace ℝ X] in
/-- Local comparison needed at the first loss. In the smaller component H,
the old label is absent at y and present at z. Excision with zero residual
degree gives the last inequality (equality suffices, as in (11)). -/
def FirstLossComparison (P : Set X) (L : X → ℝ) (active : X → Finset B) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ V v, MinComponent P L V v →
    ∀ x ∈ active v, (∃ w ∈ V, x ∉ active w) →
      ∃ b : ℝ, ∃ H u, L v + Δ ≤ b ∧ MinComponent P L H u ∧ H ⊆ V ∧
        H = connectedComponentIn {z | z ∈ P ∧ L z < b} u ∧ v ∉ H ∧
        (∃ y ∈ H, x ∉ active y) ∧ ∃ z ∈ H, x ∈ active z ∧ (active z).card ≤ (active u).card

/-- At any component minimum every active label survives throughout the
component. The induction parameter counts balls meeting the component. -/
theorem persistent_of_firstLoss {active : X → Finset B} (hp : IsCompact P)
    (hconv : Convex ℝ P) (hl : ContinuousOn L P)
    (hc : FirstLossComparison P L active) {V : Set X} {v : X}
    (hv : MinComponent P L V v) : ∀ w ∈ V, active v ⊆ active w := by
  classical
  obtain ⟨Δ, hdlt, hstep⟩ := hc
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hp.uniformContinuousOn_of_continuous hl) Δ hdlt
  obtain ⟨T, -, hfin, hcover⟩ := hp.finite_cover_balls (half_pos hd)
  let cover (U : Set X) := hfin.toFinset.filter fun c => ∃ q ∈ U, dist q c < δ / 2
  suffices h : ∀ n : ℕ, ∀ U u, MinComponent P L U u → (cover U).card = n →
      ∀ w ∈ U, active u ⊆ active w from h _ V v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U u hu hn w hw x hx
    by_contra hmiss
    obtain ⟨b, H, p, hb, hp', hsub, he, hout, ⟨y, hy, hxy⟩, z, hz, hxz, hcard⟩ :=
      hstep U u hu x hx ⟨w, hw, hmiss⟩
    have hfar (q : X) (hq : q ∈ H) : δ ≤ dist q u := by
      by_contra! hnear
      have huP := hu.2.1 hu.1
      have hi : P ∩ Metric.ball u δ ⊆ {z | z ∈ P ∧ L z < b} := by
        rintro z ⟨hz, hz'⟩
        have hd' := hδ z hz u huP (Metric.mem_ball.mp hz')
        rw [Real.dist_eq] at hd'
        exact ⟨hz, by linarith [(abs_lt.mp hd').2]⟩
      have hm := (hconv.inter (convex_ball u δ)).isPreconnected.subset_connectedComponentIn
        (show q ∈ P ∩ Metric.ball u δ from ⟨hp'.2.1 hq, Metric.mem_ball.mpr hnear⟩) hi
      rw [he] at hq hout
      rw [connectedComponentIn_eq hq] at hout
      exact hout (hm ⟨huP, Metric.mem_ball_self hd⟩)
    have hlt : cover H ⊂ cover U := by
      apply (ssubset_iff_of_subset ?_).mpr
      · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hcover (hu.2.1 hu.1))
        obtain ⟨ht, huc⟩ := Set.mem_iUnion.mp hc
        have hdist := Metric.mem_ball.mp huc
        refine ⟨c, mem_filter.mpr ⟨hfin.mem_toFinset.mpr ht, u, hu.1, hdist⟩, fun hh => ?_⟩
        obtain ⟨q, hq, hqc⟩ := (mem_filter.mp hh).2
        linarith [dist_triangle q c u, dist_comm u c, hfar q hq]
      · intro c hc
        obtain ⟨ht, q, hq, hqc⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨ht, q, hsub hq, hqc⟩
    have hi := ih (cover H).card (hn ▸ card_lt_card hlt) H p hp' rfl
    have heq := Finset.eq_of_subset_of_card_le (hi z hz) hcard
    exact hxy (hi y hy (heq.symm ▸ hxz))

omit [NormedSpace ℝ X] in
/-- The entire box is one component at any price above the maximum. -/
theorem top_minComponent (hp : IsCompact P) (hc : IsPreconnected P)
    (hl : ContinuousOn L P) {v : X} (hv : v ∈ P) (hm : ∀ q ∈ P, L v ≤ L q) :
    MinComponent P L P v := by
  obtain ⟨z, hz, hmax⟩ := hp.exists_isMaxOn ⟨v, hv⟩ hl
  refine ⟨hv, Set.Subset.rfl, hm, L z + 1, Set.Subset.antisymm ?_ ?_⟩
  · exact hc.subset_connectedComponentIn hv fun q hq =>
      ⟨hq, (show L q ≤ L z from hmax hq).trans_lt (lt_add_one _)⟩
  · exact fun q hq => (connectedComponentIn_subset _ _ hq).1

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s₀ : S} {ℓ D : I → ℝ} {h W : ℝ}

/-- Strict members of a fixed finite list of safe rows at continuation E. -/
def strictLabels (G : Game A) (s₀ : S) (labels : Finset (MixedRow A s₀))
    (E : I → ℝ) : Finset (MixedRow A s₀) := by
  classical
  exact labels.filter fun x => ∀ i, bestSoloReceiptLt G s₀ x i (E i)

/-- The full-box consequence of the local count. Noncontrollers need no tests
in the label data. The global return of the label is proved by finite descent. -/
theorem strict_floor_of_local_count (hm : PriceMinimum G s₀ ℓ h W D)
    (hl : HasLimitingMinmax G s₀ ℓ) (hh : 0 < h)
    {labels : Finset (MixedRow A s₀)}
    (ht : ∀ x ∈ labels, IsSafeProduct G s₀ x ∧
      ∀ i, IsController G s₀ x i → bestSoloReceiptLt G s₀ x i (ℓ i - h / 4) →
        ProtectsPlayer G s₀ x (fun j => ℓ j - h / 4) i)
    (hn : 0 < (strictLabels G s₀ labels D).card)
    (hc : FirstLossComparison (priceBox G ℓ h) (fun E => treePrice G s₀ ℓ E h W)
      (strictLabels G s₀ labels)) :
    ∃ x : MixedRow A s₀, IsProtectedSafe G s₀ x (fun i => ℓ i - h / 4) ∧
      ∀ i, bestSoloReceiptLt G s₀ x i (ℓ i - h / 2) := by
  classical
  have hp : IsCompact (priceBox G ℓ h) := isCompact_Icc
  have hv : Convex ℝ (priceBox G ℓ h) := convex_Icc _ _
  have hm' := top_minComponent hp hv.isPreconnected hm.continuous.continuousOn hm.mem hm.min
  have hf : (fun i => ℓ i - h / 2) ∈ priceBox G ℓ h := ⟨le_rfl, hm.mem.1.trans hm.mem.2⟩
  obtain ⟨x, hx⟩ := card_pos.mp hn
  have ha := persistent_of_firstLoss hp hv hm.continuous.continuousOn hc hm' _ hf hx
  unfold strictLabels at ha
  obtain ⟨hx', hstrict⟩ := mem_filter.mp ha
  exact ⟨x, protected_of_controller_tests (ht x hx').1 hl hh (ht x hx').2, hstrict⟩

end Uniform.Frontier.Cardozo
