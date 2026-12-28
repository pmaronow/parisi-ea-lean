module
public import Parisi.FourReplicas.Statements.Pivot

namespace Parisi.FourReplicas.Proofs

open MeasureTheory

private lemma proj_measurable : Measurable (fun R : Arr => R 0 1) :=
  (measurable_pi_apply 1).comp (measurable_pi_apply 0)

private lemma proj_continuous : Continuous (fun R : Arr => R 0 1) :=
  (continuous_apply 1).comp (continuous_apply 0)

private lemma test_integrable_arr (f : C(Signed, ℝ)) (μ : Measure Arr) [IsFiniteMeasure μ] :
    Integrable (fun R : Arr => f (R 0 1)) μ :=
  Continuous.integrable_of_hasCompactSupport (f.continuous.comp proj_continuous)
    (HasCompactSupport.of_compactSpace _)

private lemma test_integrable_signed (f : C(Signed, ℝ)) (μ : Measure Signed) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Continuous.integrable_of_hasCompactSupport f.continuous
    (HasCompactSupport.of_compactSpace _)

private lemma marginal_eq {ν : OrderLaw} {Λ : Law Arr} (h : IsCascade ν Λ) :
    Λ.toMeasure.map (fun R : Arr => R 0 1) = (onSigned ν).toMeasure := by
  have h' := congrArg ProbabilityMeasure.toMeasure h.2.2.2
  rwa [ProbabilityMeasure.toMeasure_map] at h'

public theorem FourMarginal : Parisi.FourMarginalStatement := by
  intro ν Λ h
  refine ⟨proj_measurable, fun f => ⟨test_integrable_arr f _,
    test_integrable_signed f _, ?_⟩⟩
  rw [← marginal_eq h]
  exact (integral_map proj_measurable.aemeasurable
    (f.continuous.aestronglyMeasurable)).symm

end Parisi.FourReplicas.Proofs
