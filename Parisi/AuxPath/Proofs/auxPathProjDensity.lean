module
public import Parisi.AuxPath.Statements.Project

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory

private theorem gaussianPDFReal_std_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]

private theorem prod_gaussianPDFReal_std_eq (I : Type) [Fintype I] (z : I → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (z i)) =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I *
        Real.exp (-(Parisi.Local.sqNorm z) / 2) := by
  simp only [gaussianPDFReal_std_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  unfold Parisi.Local.sqNorm
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

public theorem auxPathProjDensity : Parisi.auxPathProjDensityStatement := by
  unfold Parisi.auxPathProjDensityStatement
  intro I _ h
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I, by positivity, ?_⟩
  have hfun :
      (fun z : I → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) =
        (fun z : I → ℝ => ENNReal.ofReal
          ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I *
            Real.exp (-(Parisi.Local.sqNorm z) / 2))) := by
    funext z
    rw [prod_gaussianPDFReal_std_eq]
  rw [h, hfun]

end Parisi.AuxPath.Proofs
