module
public import Parisi.PinLikelihood.Statements.Rows

open scoped Classical
namespace Parisi.PinLikelihood.Proofs

open Parisi.Local Parisi.Spatial

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem plShift_eq_edge_sum (p : Parisi.Parameters) (B : Finset (Parisi.Torus d L))
    (y : Parisi.Torus d L) (z : Parisi.Noise (Parisi.Torus d L)) :
    Parisi.plShift p B y z = ∑ e : Parisi.Edge (Parisi.Torus d L),
      (if y ∉ B ∧ Sum.inr e ∈ Parisi.Spatial.incident B ∧ y ∈ e.val then
        Parisi.amplitudes p (Parisi.torusK d L) (.inr e) else 0) * z (.inr e) := by
  unfold Parisi.plShift Parisi.Local.lin Parisi.plRow
  rw [Fintype.sum_sum_type]
  simp

public theorem plShiftEval : Parisi.plShiftEvalStatement := by
  unfold Parisi.plShiftEvalStatement
  intro p d L B y z
  rw [plShift_eq_edge_sum]
  by_cases hy : y ∈ B
  · simp [hy]
  · have hite : (if y ∈ B then (0 : ℝ) else Parisi.Spatial.tiltField p B y z) =
        Parisi.Spatial.tiltField p B y z := by
      simp [hy]
    rw [hite]
    unfold Parisi.Spatial.tiltField
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : Sum.inr e ∈ Parisi.Spatial.incident B ∧ y ∈ e.val
    · simp [hy, h]
    · simp [hy, h]

end Parisi.PinLikelihood.Proofs
