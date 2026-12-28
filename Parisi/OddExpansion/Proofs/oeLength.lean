module
public import Parisi.OddExpansion.Statements.High

namespace Parisi.OddExpansion.Proofs

open Parisi Parisi.Spatial

private lemma radius_eq_sum_min {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L) :
    radius s = ∑ i, min (s i).val (-s i).val := by
  unfold radius torusDist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, zero_sub, sub_zero, min_comm]

private lemma lengthSq_eq_sum {d : Parisi.Dim} {L : Parisi.Side} (s : Parisi.Torus d L) :
    lengthSq s = ∑ i, ((min (s i).val (-s i).val : ℕ) : ℝ) ^ 2 := by
  unfold lengthSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_min]

public theorem oeLength : Parisi.oeLengthStatement := by
  unfold Parisi.oeLengthStatement
  intro d L s
  have hr : ((radius s : ℕ) : ℝ) = ∑ i, ((min (s i).val (-s i).val : ℕ) : ℝ) := by
    rw [radius_eq_sum_min, Nat.cast_sum]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Parisi.Axis d)),
      (0 : ℝ) ≤ ((min (s i).val (-s i).val : ℕ) : ℝ) :=
    fun i _ => Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ ((radius s : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_le_left h0, lengthSq_eq_sum, hr]
  exact Finset.sum_sq_le_sq_sum_of_nonneg hnn

end Parisi.OddExpansion.Proofs
