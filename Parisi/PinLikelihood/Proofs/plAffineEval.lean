module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

open MeasureTheory ProbabilityTheory

private theorem standard_integral_eq_density (g : ℝ → ℝ) :
    (∫ h, g h ∂Parisi.standard) = ∫ h, gaussianPDFReal 0 1 h * g h := by
  unfold Parisi.standard
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul]

private theorem integral_affine_comp (a b : ℝ) (ha : 0 < a) (G : ℝ → ℝ) :
    (∫ h, a * G (a * h + b)) = ∫ x, G x := by
  have h2 : (∫ x, G (x + b)) = ∫ x, G x := integral_add_right_eq_self G b
  have h3 : (∫ h, G (a * h + b)) = |a⁻¹| • ∫ x, G (x + b) :=
    Measure.integral_comp_mul_left (fun x => G (x + b)) a
  rw [integral_const_mul, h3, h2, smul_eq_mul, abs_of_pos (inv_pos.mpr ha),
    mul_inv_cancel_left₀ ha.ne']

public theorem plAffineEval : Parisi.plAffineEvalStatement := by
  unfold Parisi.plAffineEvalStatement
  intro hD a b ha f _hf _hbd
  have hD' : ∀ a b h : ℝ,
      gaussianPDFReal 0 1 h * Parisi.plAffine a b h = a * gaussianPDFReal 0 1 (a * h + b) :=
    hD
  calc (∫ h, Parisi.plAffine a b h * f (a * h + b) ∂Parisi.standard)
      = ∫ h, gaussianPDFReal 0 1 h * (Parisi.plAffine a b h * f (a * h + b)) :=
        standard_integral_eq_density (fun h => Parisi.plAffine a b h * f (a * h + b))
    _ = ∫ h, a * (gaussianPDFReal 0 1 (a * h + b) * f (a * h + b)) := by
        congr 1
        funext h
        calc gaussianPDFReal 0 1 h * (Parisi.plAffine a b h * f (a * h + b))
            = (gaussianPDFReal 0 1 h * Parisi.plAffine a b h) * f (a * h + b) := by ring
          _ = (a * gaussianPDFReal 0 1 (a * h + b)) * f (a * h + b) := by rw [hD' a b h]
          _ = a * (gaussianPDFReal 0 1 (a * h + b) * f (a * h + b)) := by ring
    _ = ∫ x, gaussianPDFReal 0 1 x * f x :=
        integral_affine_comp a b ha (fun x => gaussianPDFReal 0 1 x * f x)
    _ = ∫ h, f h ∂Parisi.standard := (standard_integral_eq_density f).symm

end Parisi.PinLikelihood.Proofs
