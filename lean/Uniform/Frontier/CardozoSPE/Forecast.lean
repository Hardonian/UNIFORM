/-
Copyright (c) 2026 UNIFORM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UNIFORM Contributors
-/
module

public import Uniform.Frontier.CardozoSPE.Period
public import Uniform.Frontier.CardozoSPE.Rates

/-! # Independent action interpolation for the five-player table -/

@[expose] public noncomputable section

open Uniform.MathEconLib991 Uniform.Cardozo Uniform.CardozoAbsorbing2026

namespace Uniform.Frontier.CardozoQuittingSPE2026

namespace Counterexample

abbrev Player := Fin 5
abbrev Vector := Player → ℝ

def waitAll {K : Type} [Field K] (p : Player → K) :=
  (1 - p 1) * (1 - p 2) * (1 - p 3) * (1 - p 4)

def waitPay {K : Type} [Field K] (p : Player → K) (i : Player) (v : K) :=
  match i with
  | 0 => waitAll p * v + (1 - waitAll p) - 1000000 * p 3 * p 4
  | 1 => (1 - p 0) * ((1 - p 2) * (1 - p 3) * (1 - p 4) * v +
      (4 * p 2 + 2 * p 3 - p 4)) + 2 * p 0
  | 2 => (1 - p 0) * ((p 1 + p 4) / 4 - p 3) + p 0 +
      (1 - p 1) * (1 - p 3) * (1 - p 4) * ((1 - p 0) * v + p 0 / 200)
  | 3 => (1 - p 0) * ((1 - p 1) * (1 - p 2) * (1 - p 4) * v +
      (4 * p 4 - p 1 - p 2)) + 20 * p 0
  | 4 => (1 - p 0) * ((1 - p 1) * (1 - p 2) * (1 - p 3) * v +
      (2 * p 1 + 4 * p 3 - p 2)) + 2 * p 0

def quitPay {K : Type} [Field K] (p : Player → K) (i : Player) :=
  match i with
  | 0 => (101 / 100) * (1 - waitAll p) - 1000000 * p 3 * p 4
  | 1 => p 0
  | 2 => (1 - p 0) * ((p 1 + p 4) / 4 - p 3) + p 0
  | 3 => p 0 + 8 * (1 - p 0) * p 4
  | 4 => p 0

def forecast {K : Type} [Field K] (p : Player → K) (i : Player) (v : K) :=
  (1 - p i) * waitPay p i v + p i * quitPay p i

def bits {K : Type} [Field K] (b : Player → Bool) (i : Player) : K :=
  if b i then 1 else 0

lemma table_rat (b : Player → Bool) (i : Player) :
    forecast (bits b) i (0 : ℚ) = if ∃ j, b j = true then fiveGame.payoff b i else 0 := by
  have eq : b = ![b 0, b 1, b 2, b 3, b 4] := by funext j; fin_cases j <;> rfl
  rw [eq]
  generalize b 0 = a, b 1 = c, b 2 = d, b 3 = e, b 4 = f
  cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> revert i <;> decide +kernel

lemma table_real (b : Player → Bool) (i : Player) :
    forecast (bits b) i (0 : ℝ) = if ∃ j, b j = true then (fiveGame.payoff b i : ℝ) else 0 := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (table_rat b i)
  rw [apply_ite (fun r : ℚ => (r : ℝ)), Rat.cast_zero] at h
  rw [← h]
  fin_cases i <;> simp [forecast, waitPay, quitPay, waitAll, bits,
    apply_ite (fun r : ℚ => (r : ℝ))]

lemma change_rate (x : QuitRow Player) (i : Player) (a : Bool) :
    quitRate (soloRow x i a) = Function.update (quitRate x) i (if a then 1 else 0) := by
  funext k
  by_cases h : k = i
  · subst k; cases a <;> simp [quitRate, soloRow, FinDist.pure]; rfl
  simp [quitRate, soloRow, Function.update_of_ne h]

lemma interpolate (x : QuitRow Player) (i : Player) (v : ℝ)
    (pure : ∀ b, advance fiveGame (pureQuittingRow b) i v = forecast (bits b) i v)
    (aff : ∀ (p : Vector) (j : Player), forecast p i v =
      (1 - p j) * forecast (Function.update p j 0) i v +
      p j * forecast (Function.update p j 1) i v) :
    advance fiveGame x i v = forecast (quitRate x) i v := by
  suffices ∀ (s : Finset Player) (y : QuitRow Player) (b : Player → Bool),
      (∀ k ∉ s, y k = pureQuittingRow b k) →
      advance fiveGame y i v = forecast (quitRate y) i v from
    this Finset.univ x (fun _ => false) fun k hk => (hk (Finset.mem_univ k)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y b h
    rw [show y = pureQuittingRow b from funext fun k => h k (Finset.notMem_empty _), pure]
    have he : quitRate (pureQuittingRow b) = bits b := by
      funext k
      simp [pureQuittingRow, quitRate, bits, FinDist.pure]
      rfl
    rw [he]
  | @insert j s hj ih =>
    intro y b h
    have he (a : Bool) : advance fiveGame (soloRow y j a) i v =
        forecast (Function.update (quitRate y) j (if a then 1 else 0)) i v := by
      rw [← change_rate]
      apply ih _ (Function.update b j a)
      intro k hk
      by_cases hh : k = j
      · subst k
        simp only [soloRow, pureQuittingRow, Function.update_self]
        congr 1; exact Subsingleton.elim _ _
      simp only [soloRow, Function.update_of_ne hh, h k (by simp [hh, hk]), pureQuittingRow]
    rw [split_advance fiveGame y j, he, he]
    exact (aff (quitRate y) j).symm

end Counterexample


end Uniform.Frontier.CardozoQuittingSPE2026
