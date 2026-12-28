module
public import Parisi.RetentionIdentity.Statements.Endpoints

namespace Parisi.RetentionIdentity.Proofs

open Parisi.Local

theorem riPositive_weight_nonneg {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (s : Finset V) :
    0 ≤ bernoulliMass α s * s.card / (α * Fintype.card V) := by
  obtain ⟨h0, h1⟩ := hα
  have hb : 0 ≤ bernoulliMass α s := by
    unfold bernoulliMass
    exact mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (sub_nonneg.mpr h1.le) _)
  exact div_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) (mul_nonneg h0.le (Nat.cast_nonneg _))

theorem riPositive_term {V : Type} [Fintype V] [DecidableEq V] (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (f g : Finset V → ℝ)
    (hfg : ∀ s : Finset V, s.Nonempty → |f s| ≤ g s) (s : Finset V) :
    |if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) * f s else 0| ≤
      (if s.Nonempty then bernoulliMass α s * s.card / (α * Fintype.card V) * g s else 0) := by
  by_cases h : s.Nonempty
  · simp only [h, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg (riPositive_weight_nonneg α hα s)]
    exact mul_le_mul_of_nonneg_left (hfg s h) (riPositive_weight_nonneg α hα s)
  · simp [h]

public theorem riPositiveSum : Parisi.riPositiveSumStatement := by
  unfold Parisi.riPositiveSumStatement
  intro V _ _ _ a ha f g hfg
  unfold Parisi.Local.distinguished
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun s _ => riPositive_term a ha f g hfg s

end Parisi.RetentionIdentity.Proofs
