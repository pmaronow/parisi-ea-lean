module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private lemma smAxisCard (d : Dim) : Fintype.card (Parisi.Axis d) = d.val := by
  simp [Parisi.Axis]

private lemma smAxisSum (d : Dim) (c : Parisi.Axis d → ℝ) :
    ∑ j, 2 * (1 - c j) = 2 * ((d.val : ℝ) - ∑ j, c j) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Parisi.Axis]

public theorem SmAxisMean : Parisi.SmAxisMeanStatement := by
  intro d L k
  have hpos : (d.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (PNat.ne_zero d)
  simp only [Parisi.mean, Parisi.Spatial.lam, smAxisCard d]
  rw [smAxisSum d]
  field_simp

end Parisi.SpectralMoments.Proofs
