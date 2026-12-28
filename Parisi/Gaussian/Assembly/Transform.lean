module
public import Parisi.Gaussian.Statements.Analysis
public import Parisi.Gaussian.Statements.Transform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Moments.ComplexMGF

public section
open MeasureTheory ProbabilityTheory
namespace Parisi
open Local

theorem gaussianTransform_of_product (hp : GaussianProductStatement)
    (hs : GaussianOneTransformStatement) : GaussianTransformStatement := by
  intro I _ a
  have he (i : I) : (∫ x : ℝ, Complex.exp (a i * ↑x) ∂standard) =
      Complex.exp (a i ^ 2 / 2) := by
    simpa only [complexMGF, id_eq, standard, NNReal.coe_one, Complex.ofReal_one, one_mul] using (hs 1 (a i)).2
  have h := hp ℂ I (fun i x => Complex.exp (a i * ↑x)) (fun i => (hs 1 (a i)).1)
  simp_rw [Complex.exp_sum]
  refine ⟨h.1, h.2.trans ?_⟩
  simp_rw [he, Finset.sum_div, Complex.exp_sum]

theorem gaussianLinMeasurable : GaussianLinMeasurableStatement := by
  intro I _ a
  unfold lin
  fun_prop

theorem gaussianVarianceCast : GaussianVarianceCastStatement := by
  intro I _ a
  exact Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (a i))

theorem gaussianLinearTransform_of_transform (ht : GaussianTransformStatement)
    (hs : GaussianOneTransformStatement) (hv : GaussianVarianceCastStatement)
    (hq : GaussianSquaredCoefficientsStatement) : GaussianLinearTransformStatement := by
  intro I _ a c
  obtain ⟨hi, he⟩ := ht I (fun i => c * ↑(a i))
  obtain ⟨hj, hj'⟩ := hs (sqNorm a).toNNReal c
  have hlin (z : I → ℝ) : c * ↑(lin a z) = ∑ i, (c * ↑(a i)) * ↑(z i) := by
    simp only [lin, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  refine ⟨by simpa only [hlin] using hi, hj, ?_⟩
  rw [hj', hv I a, ← hq I a c]
  simpa only [complexMGF, hlin] using he

theorem gaussianRealImage_of_transform (hm : GaussianLinMeasurableStatement)
    (ht : GaussianLinearTransformStatement) : GaussianRealImageStatement := by
  intro I _ a
  refine ⟨hm I a, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [← complexMGF_mul_I (hm I a).aemeasurable, ← complexMGF_id_mul_I]
  exact (ht I a (t * Complex.I)).2.2

end Parisi
