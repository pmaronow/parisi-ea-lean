module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory

private theorem pointwise_square (A x y : ℝ) (hy : 0 ≤ y) (hxy : x * y = 1) :
    2 * A ≤ x + A ^ 2 * y := by
  have h1 : x ^ 2 * y = x := by
    rw [sq, mul_assoc, hxy, mul_one]
  have h2 : A * x * y = A := by
    rw [mul_assoc, hxy, mul_one]
  nlinarith [mul_nonneg (sq_nonneg (x - A)) hy]

private theorem recip_of_integrals {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f g : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ x, f x * g x = 1) (hg0 : ∀ x, 0 ≤ g x) (hA : 0 < ∫ x, f x ∂μ) :
    1 ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hmono : ∫ _x, 2 * (∫ y, f y ∂μ) ∂μ ≤ ∫ x, (f x + (∫ y, f y ∂μ) ^ 2 * g x) ∂μ :=
    integral_mono (integrable_const _) (hf.add (hg.const_mul _))
      (fun x => pointwise_square _ (f x) (g x) (hg0 x) (hfg x))
  have hR : ∫ x, (f x + (∫ y, f y ∂μ) ^ 2 * g x) ∂μ
      = (∫ x, f x ∂μ) + (∫ y, f y ∂μ) ^ 2 * (∫ x, g x ∂μ) := by
    rw [integral_add hf (hg.const_mul _), integral_const_mul]
  have hL : ∫ _x, 2 * (∫ y, f y ∂μ) ∂μ = 2 * (∫ y, f y ∂μ) := by
    simp
  rw [hR, hL] at hmono
  nlinarith

public theorem Reciprocal : Parisi.FiniteRecursion.ReciprocalStatement := by
  unfold Parisi.FiniteRecursion.ReciprocalStatement
  intro r d wz hA hB
  unfold Parisi.FiniteRecursion.GoodTilt at hA hB
  obtain ⟨hAi, hAp⟩ := hA
  obtain ⟨hBi, _hBp⟩ := hB
  have hfg : ∀ α : Parisi.Cascade.Branches r,
      Real.exp (Parisi.FiniteRecursion.tilt d 1 (Parisi.Cascade.pathMarks α wz.2)) *
        Real.exp (Parisi.FiniteRecursion.tilt d (-1) (Parisi.Cascade.pathMarks α wz.2)) = 1 := by
    intro α
    rw [← Real.exp_add]
    have h : Parisi.FiniteRecursion.tilt d 1 (Parisi.Cascade.pathMarks α wz.2) +
        Parisi.FiniteRecursion.tilt d (-1) (Parisi.Cascade.pathMarks α wz.2) = 0 := by
      unfold Parisi.FiniteRecursion.tilt
      ring
    rw [h, Real.exp_zero]
  exact recip_of_integrals wz.1.toMeasure
    (fun α => Real.exp (Parisi.FiniteRecursion.tilt d 1 (Parisi.Cascade.pathMarks α wz.2)))
    (fun α => Real.exp (Parisi.FiniteRecursion.tilt d (-1) (Parisi.Cascade.pathMarks α wz.2)))
    hAi hBi hfg (fun α => (Real.exp_pos _).le) hAp

end Parisi.FiniteRecursion.Proofs
