module
public import Parisi.PinLikelihood.Statements.Rows

namespace Parisi.PinLikelihood.Proofs

private lemma torusK_le_inv_two_d (d : Dim) (L : Side) (x y : Torus d L) :
    torusK d L x y ≤ (2 * (d.val : ℝ))⁻¹ := by
  unfold torusK
  split_ifs
  · exact le_rfl
  · positivity

public theorem plPointVariance : Parisi.plPointVarianceStatement := by
  unfold Parisi.plPointVarianceStatement
  intro p d L B y
  have hd : (0 : ℝ) < 2 * (d.val : ℝ) := by
    have : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
    linarith
  unfold Parisi.plV Parisi.Spatial.tiltVar
  split_ifs
  · exact div_nonneg (mul_nonneg p.ht.le (Nat.cast_nonneg _)) hd.le
  · calc ∑ x ∈ B, p.t * torusK d L x y
        ≤ ∑ x ∈ B, p.t * (2 * (d.val : ℝ))⁻¹ :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (torusK_le_inv_two_d d L x y) p.ht.le
      _ = p.t * B.card / (2 * (d.val : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

end Parisi.PinLikelihood.Proofs
