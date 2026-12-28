module
public import Parisi.AuxPath.Statements.Tilt

namespace Parisi.AuxPath.Proofs

open MeasureTheory Parisi.AuxPath

public theorem auxPathTiltBounds : Parisi.auxPathTiltBoundsStatement := by
  unfold Parisi.auxPathTiltBoundsStatement
  intro A inst μ m f hn g b hg hb
  have hI : Integrable (fun y => Real.exp (m * (f y - logMean μ m f))) μ.toMeasure :=
    hn.2.1
  have hmass : ∫ y, Real.exp (m * (f y - logMean μ m f)) ∂μ.toMeasure = 1 := by
    have h := hn.2.2.1
    unfold tilt at h
    simpa using h
  have hpt : ∀ y, ‖Real.exp (m * (f y - logMean μ m f)) * g y‖
      ≤ b * Real.exp (m * (f y - logMean μ m f)) := by
    intro y
    have hpos : 0 < Real.exp (m * (f y - logMean μ m f)) := Real.exp_pos _
    simp only [norm_mul, Real.norm_of_nonneg hpos.le, Real.norm_eq_abs]
    nlinarith [hb y, hpos]
  have hint : Integrable (fun y => Real.exp (m * (f y - logMean μ m f)) * g y) μ.toMeasure :=
    Integrable.mono' (hI.const_mul b)
      (hI.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  unfold tilt
  rw [← Real.norm_eq_abs]
  calc ‖∫ y, Real.exp (m * (f y - logMean μ m f)) * g y ∂μ.toMeasure‖
      ≤ ∫ y, b * Real.exp (m * (f y - logMean μ m f)) ∂μ.toMeasure :=
        norm_integral_le_of_norm_le (hI.const_mul b) (ae_of_all _ hpt)
    _ = b * ∫ y, Real.exp (m * (f y - logMean μ m f)) ∂μ.toMeasure := by
        rw [integral_const_mul]
    _ = b := by rw [hmass, mul_one]

end Parisi.AuxPath.Proofs
