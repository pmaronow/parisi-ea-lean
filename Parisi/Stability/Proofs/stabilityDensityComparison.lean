module
public import Parisi.Stability.Statements.Segment

namespace Parisi.Stability.Proofs

open MeasureTheory ProbabilityTheory Set

private lemma sq_le_four_of_abs_le_two {y : ℝ} (h : |y| ≤ 2) : y ^ 2 ≤ 4 := by
  have h1 : |y| ^ 2 = y ^ 2 := sq_abs y
  have h2 : 0 ≤ |y| := abs_nonneg y
  nlinarith

public theorem stabilityDensityComparison : Parisi.stabilityDensityComparisonStatement := by
  intro v hv a b c hpdf g hg hgb
  have hsq : ∀ x, g x ^ 2 ≤ 4 := fun x => sq_le_four_of_abs_le_two (hgb x)
  have hnn : ∀ x, 0 ≤ g x ^ 2 := fun x => sq_nonneg (g x)
  have hgsq : Continuous fun x => g x ^ 2 := hg.pow 2

  have hbd : ∀ᵐ x ∂(volume : Measure ℝ), ‖g x ^ 2‖ ≤ 4 := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact hsq x
  have hint_pdf : Integrable (fun x => gaussianPDFReal 0 v x * g x ^ 2) := by
    refine Integrable.mul_bdd (c := 4) (integrable_gaussianPDFReal 0 v) ?_ ?_
    · exact hgsq.aestronglyMeasurable
    · exact hbd

  have hrhs : ∫ x, g x ^ 2 ∂gaussianReal 0 v = ∫ x, gaussianPDFReal 0 v x * g x ^ 2 := by
    rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul]

  have hlhs : c * (∫ x in Ioc a b, g x ^ 2) = ∫ x in Ioc a b, c * g x ^ 2 :=
    (integral_const_mul c _).symm

  have hmono : ∫ x in Ioc a b, c * g x ^ 2 ≤ ∫ x in Ioc a b, gaussianPDFReal 0 v x * g x ^ 2 := by
    refine setIntegral_mono_on ((hgsq.const_mul c).integrableOn_Ioc) hint_pdf.integrableOn
      measurableSet_Ioc ?_
    intro x hx
    have hxI : x ∈ Icc a b := Ioc_subset_Icc_self hx
    exact mul_le_mul_of_nonneg_right (hpdf x hxI) (hnn x)

  have hle : ∫ x in Ioc a b, gaussianPDFReal 0 v x * g x ^ 2
      ≤ ∫ x, gaussianPDFReal 0 v x * g x ^ 2 :=
    setIntegral_le_integral hint_pdf
      (ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg 0 v x) (hnn x))
  rw [hlhs, hrhs]
  exact hmono.trans hle

end Parisi.Stability.Proofs
