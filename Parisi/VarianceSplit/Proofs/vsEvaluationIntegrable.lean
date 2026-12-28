module
public import Parisi.VarianceSplit.Statements.Fixed

namespace Parisi.VarianceSplit.Proofs

open MeasureTheory

private lemma vsEvaluation_norm_le (f : C(Parisi.Signed, ℝ)) (ν : Parisi.Law Parisi.Signed) :
    ‖∫ x, f x ∂ν.toMeasure‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (f := fun x => f x) (C := ‖f‖)
    (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)
  rw [probReal_univ, mul_one] at h
  exact h

public theorem vsEvaluationIntegrable : Parisi.vsEvaluationIntegrableStatement := by
  intro hB X _ P Q hQ f
  dsimp only
  have hcont : Continuous fun ν : Parisi.Law Parisi.Signed => ∫ x, f x ∂ν.toMeasure :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  have hm : Measurable fun z => ∫ x, f x ∂(Q z).toMeasure :=
    hcont.measurable.comp hQ
  have hb : ∀ z, ‖∫ x, f x ∂(Q z).toMeasure‖ ≤ ‖f‖ :=
    fun z => vsEvaluation_norm_le f (Q z)
  refine ⟨hm, ?_, ?_⟩
  · exact Integrable.of_bound hm.aestronglyMeasurable ‖f‖ (Filter.Eventually.of_forall hb)
  · refine Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb z) 2

end Parisi.VarianceSplit.Proofs

public theorem Parisi.vsEvaluationIntegrable : Parisi.vsEvaluationIntegrableStatement :=
  Parisi.VarianceSplit.Proofs.vsEvaluationIntegrable
