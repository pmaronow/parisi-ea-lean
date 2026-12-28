module
public import Parisi.ParisiMinimum.Statements.Convexity

namespace Parisi.ParisiMinimum.Proofs

open MeasureTheory

private lemma mix_self_eq (μ : Parisi.OrderLaw) (θ : Parisi.UnitQ) :
    Parisi.Cascade.mix μ μ θ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  show ENNReal.ofReal (1 - θ.val) • μ.toMeasure + ENNReal.ofReal θ.val • μ.toMeasure
    = μ.toMeasure
  rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr θ.property.2) θ.property.1,
    sub_add_cancel, ENNReal.ofReal_one, one_smul]

private lemma mix_zero_eq (μ ν : Parisi.OrderLaw) (θ : Parisi.UnitQ) (h : θ.val = 0) :
    Parisi.Cascade.mix μ ν θ = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  show ENNReal.ofReal (1 - θ.val) • μ.toMeasure + ENNReal.ofReal θ.val • ν.toMeasure
    = μ.toMeasure
  rw [h]
  simp

private lemma mix_one_eq (μ ν : Parisi.OrderLaw) (θ : Parisi.UnitQ) (h : θ.val = 1) :
    Parisi.Cascade.mix μ ν θ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  show ENNReal.ofReal (1 - θ.val) • μ.toMeasure + ENNReal.ofReal θ.val • ν.toMeasure
    = ν.toMeasure
  rw [h]
  simp

public theorem BoundaryMix : Parisi.ParisiMinimum.BoundaryMixStatement := by
  intro μ ν θ hcase F
  rcases hcase with h | h | h
  · rw [h, mix_self_eq]
    ring
  · rw [mix_zero_eq μ ν θ h, h]
    ring
  · rw [mix_one_eq μ ν θ h, h]
    ring

end Parisi.ParisiMinimum.Proofs
