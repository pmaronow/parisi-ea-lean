module
public import Parisi.ScheduleBounds.Statements.Scalar

namespace Parisi.ScheduleBounds.Proofs

private theorem dim_one_le (d : Parisi.Dim) : (1 : ℝ) ≤ (d.val : ℝ) := by
  exact_mod_cast d.pos

private theorem dim_pos (d : Parisi.Dim) : (0 : ℝ) < (d.val : ℝ) :=
  lt_of_lt_of_le one_pos (dim_one_le d)

private theorem ratio_eq (d : Parisi.Dim) (D : ℝ) (m : ℕ) :
    Parisi.Spatial.budget d D m * (d.val : ℝ)⁻¹ = Real.rpow d.val (-1 + D / m) := by
  unfold Parisi.Spatial.budget
  have h := Real.rpow_add (dim_pos d) (-1) (D / m)
  rw [Real.rpow_neg_one] at h
  exact (mul_comm _ _).trans h.symm

private theorem ratio_le (d : Parisi.Dim) (D : ℝ) (m : ℕ) (h : D / m ≤ 1 / 4) :
    Real.rpow d.val (-1 + D / m) ≤ Real.rpow d.val (-(3 / 4) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (dim_one_le d) (by linarith)

public theorem sbRatioUpper : Parisi.sbRatioUpperStatement := by
  unfold Parisi.sbRatioUpperStatement
  intro d D m h
  exact ⟨ratio_eq d D m, ratio_le d D m h⟩

end Parisi.ScheduleBounds.Proofs
