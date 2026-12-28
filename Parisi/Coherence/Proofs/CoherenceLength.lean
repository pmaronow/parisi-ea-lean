module
public import Parisi.Coherence.Statements.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Parisi

private theorem shortest_term_eq {d : Dim} {L : Side} (x z : Torus d L) (i : Axis d) :
    min (x i - z i).val (z i - x i).val = min ((z - x) i).val (-((z - x) i)).val := by
  have h : x i - z i = -(z i - x i) := (neg_sub (z i) (x i)).symm
  show min (x i - z i).val (z i - x i).val = min (z i - x i).val (-(z i - x i)).val
  rw [h, min_comm]

private theorem torusDist_eq_sum {d : Dim} {L : Side} (x z : Torus d L) :
    (torusDist x z : ℝ) =
      ∑ i, ((min ((z - x) i).val (-((z - x) i)).val : ℕ) : ℝ) := by
  unfold torusDist
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [shortest_term_eq x z i]

private theorem lengthSq_eq_sum {d : Dim} {L : Side} (x z : Torus d L) :
    Spatial.lengthSq (z - x) =
      ∑ i, ((min ((z - x) i).val (-((z - x) i)).val : ℕ) : ℝ) ^ 2 := by
  unfold Spatial.lengthSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_min]

public theorem CoherenceLength : CoherenceLengthStatement := by
  unfold CoherenceLengthStatement
  intro d L x z
  rw [lengthSq_eq_sum x z, torusDist_eq_sum x z]
  refine ⟨Finset.sum_nonneg fun i _ => sq_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.cast_nonneg _

end Parisi

namespace Parisi.Coherence.Proofs

public theorem CoherenceLength : Parisi.CoherenceLengthStatement :=
  Parisi.CoherenceLength

end Parisi.Coherence.Proofs
