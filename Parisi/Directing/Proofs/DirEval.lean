module
public import Parisi.Directing.Statements.Moments

namespace Parisi.Directing.Proofs

open MeasureTheory

private lemma test_integral_measurable [BorelSpace (Parisi.Law Parisi.Signed)]
    (f : C(Parisi.Signed, ℝ)) :
    Measurable fun ν : Parisi.Law Parisi.Signed => ∫ x, f x ∂ν.toMeasure :=
  (ProbabilityMeasure.continuous_integral_continuousMap f).measurable

private lemma test_integral_norm_le (f : C(Parisi.Signed, ℝ)) (ν : Parisi.Law Parisi.Signed) :
    ‖∫ x, f x ∂ν.toMeasure‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (C := ‖f‖)
    (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)
  simpa using h

public theorem DirEval : Parisi.DirEvalStatement := by
  unfold Parisi.DirEvalStatement
  intro _ Z _ n f u hu
  have hg : ∀ j : Fin n, Measurable fun z => ∫ x, f j x ∂(u j z).toMeasure :=
    fun j => (test_integral_measurable (f j)).comp (hu j)
  have hmeas : Measurable fun z => ∏ j, ∫ x, f j x ∂(u j z).toMeasure :=
    Finset.measurable_prod Finset.univ fun j _ => hg j
  refine ⟨hmeas, ?_⟩
  intro μ _
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∏ j, ‖f j‖)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  gcongr with j
  simpa only [Real.norm_eq_abs] using test_integral_norm_le (f j) (u j z)

end Parisi.Directing.Proofs
