module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

private noncomputable def shortCoord {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) (i : Parisi.Axis d) : ℝ :=
  min ((s i).val : ℝ) ((-s i).val : ℝ)

private theorem shortCoord_nonneg {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) (i : Parisi.Axis d) : 0 ≤ shortCoord s i :=
  le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem lengthSq_eq_sum {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) :
    Parisi.Spatial.lengthSq s = ∑ i, (shortCoord s i) ^ 2 := by
  unfold Parisi.Spatial.lengthSq shortCoord
  rfl

private theorem radius_cast_eq_sum {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) :
    ((Parisi.Spatial.radius s : ℕ) : ℝ) = ∑ i, shortCoord s i := by
  unfold Parisi.Spatial.radius Parisi.torusDist shortCoord
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.zero_apply, zero_sub, sub_zero, Nat.cast_min]
  exact min_comm _ _

public theorem ppLength : Parisi.ppLengthStatement := by
  intro d L s
  rw [lengthSq_eq_sum, radius_cast_eq_sum]
  rw [Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg fun i _ => shortCoord_nonneg s i,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => shortCoord_nonneg s i⟩

end Parisi.PinnedPairing.Proofs
