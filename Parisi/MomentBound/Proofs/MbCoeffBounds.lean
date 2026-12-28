module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private theorem mb_torusK_nonneg (d : Dim) (L : Side) (x z : Torus d L) :
    0 ≤ Parisi.torusK d L x z := by
  dsimp only [Parisi.torusK]
  split_ifs
  · positivity
  · exact le_rfl

private theorem mb_torusK_le (d : Dim) (L : Side) (x z : Torus d L) :
    Parisi.torusK d L x z ≤ (2 * (d.val : ℝ))⁻¹ := by
  dsimp only [Parisi.torusK]
  split_ifs
  · exact le_rfl
  · positivity

private theorem mb_coeff_bound (d : Dim) (L : Side) (x z : Torus d L) :
    |Parisi.mbCoeff x z| ≤ Parisi.torusK d L x z
        + Parisi.torusK d L (x + Parisi.Spatial.unit d L) z ∧
    |Parisi.mbCoeff x z| ≤ (2 * (d.val : ℝ))⁻¹ := by
  unfold Parisi.mbCoeff
  split_ifs
  · rw [abs_zero]
    exact ⟨add_nonneg (mb_torusK_nonneg d L x z)
      (mb_torusK_nonneg d L (x + Parisi.Spatial.unit d L) z), by positivity⟩
  · have h1 := mb_torusK_nonneg d L x z
    have h2 := mb_torusK_nonneg d L (x + Parisi.Spatial.unit d L) z
    have h3 := mb_torusK_le d L x z
    have h4 := mb_torusK_le d L (x + Parisi.Spatial.unit d L) z
    constructor
    · rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [abs_sub_le_iff]
      constructor <;> linarith

public theorem MbCoeffBounds : Parisi.MbCoeffBoundsStatement := by
  unfold Parisi.MbCoeffBoundsStatement
  intro d L h
  unfold Parisi.mbKernelRows at h
  have hrow : ∀ x : Torus d L, ∑ z, Parisi.torusK d L x z = 1 :=
    fun x => (h.1 x).2
  unfold Parisi.mbCoeffBounds
  intro x
  refine ⟨?_, fun z => (mb_coeff_bound d L x z).2⟩
  have hsum : ∑ z, |Parisi.mbCoeff x z|
      ≤ ∑ z, (Parisi.torusK d L x z
        + Parisi.torusK d L (x + Parisi.Spatial.unit d L) z) :=
    Finset.sum_le_sum fun z _ => (mb_coeff_bound d L x z).1
  rw [Finset.sum_add_distrib, hrow x, hrow (x + Parisi.Spatial.unit d L)] at hsum
  linarith

end Parisi.MomentBound.Proofs
