module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory

private theorem plAffine_zero_eq_of_sq (c t : ℝ) (ht : t ^ 2 = 1 - c) (h : ℝ) :
    Parisi.plAffine t 0 h = t * Real.exp (c * h ^ 2 / 2) := by
  unfold Parisi.plAffine
  have hexp : (h ^ 2 - (t * h + 0) ^ 2) / 2 = c * h ^ 2 / 2 := by
    rw [add_zero, mul_pow, ht]
    ring
  rw [hexp]

public theorem plGaussianSquare : Parisi.plGaussianSquareStatement := by
  intro H c hc
  have hpos : (0 : ℝ) < 1 - c := by linarith
  have htpos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr hpos
  have ht2 : Real.sqrt (1 - c) ^ 2 = 1 - c := Real.sq_sqrt hpos.le
  obtain ⟨hint, hEq⟩ := H (Real.sqrt (1 - c)) 0 htpos
  have hprob : IsProbabilityMeasure Parisi.standard := by
    unfold Parisi.standard
    infer_instance
  have hone : (∫ h, Parisi.plAffine (Real.sqrt (1 - c)) 0 h ∂Parisi.standard) = 1 := by
    have h1 := hEq (fun _ => (1 : ℝ)) measurable_const (by simp)
    simpa using h1
  have hfun : Parisi.plAffine (Real.sqrt (1 - c)) 0 =
      fun h => Real.sqrt (1 - c) * Real.exp (c * h ^ 2 / 2) :=
    funext (plAffine_zero_eq_of_sq c _ ht2)
  rw [hfun] at hint hone
  rw [integral_const_mul] at hone
  show Integrable (fun h : ℝ => Real.exp (c * h ^ 2 / 2)) Parisi.standard ∧
    (∫ h, Real.exp (c * h ^ 2 / 2) ∂Parisi.standard) = (Real.sqrt (1 - c))⁻¹
  refine ⟨?_, ?_⟩
  · convert hint.const_mul (Real.sqrt (1 - c))⁻¹ using 1
    funext h
    rw [← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul]
  · exact eq_inv_of_mul_eq_one_right hone

end Parisi.PinLikelihood.Proofs
