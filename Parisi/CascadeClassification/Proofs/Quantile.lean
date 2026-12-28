module
public import Parisi.CascadeClassification.Statements.Approximation
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ArrayGeometry

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory Set

private lemma isProb_map_val (ν : Parisi.OrderLaw) :
    IsProbabilityMeasure (ν.toMeasure.map (fun t : Parisi.UnitQ => t.val)) := by
  have hm : Measurable (fun t : Parisi.UnitQ => t.val) := measurable_subtype_coe
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

private lemma support_map_val (ν : Parisi.OrderLaw) :
    ∀ᵐ x ∂(ν.toMeasure.map (fun t : Parisi.UnitQ => t.val)), x ∈ Icc (0:ℝ) 1 := by
  have hm : Measurable (fun t : Parisi.UnitQ => t.val) := measurable_subtype_coe
  have hset : MeasurableSet {x : ℝ | x ∈ Icc (0:ℝ) 1} := measurableSet_Icc
  rw [ae_map_iff hm.aemeasurable hset]
  exact ae_of_all _ (fun t => t.property)

public theorem Quantile : Parisi.CascadeClassification.QuantileStatement := by
  unfold Parisi.CascadeClassification.QuantileStatement Parisi.CascadeClassification.QuantileFor
  intro ν
  have := isProb_map_val ν
  have hs := support_map_val ν
  refine ⟨OAI.IsingPerceptron.quantileFunction (ν.toMeasure.map (fun t : Parisi.UnitQ => t.val)),
    ?_, ?_, ?_⟩
  · exact OAI.IsingPerceptron.monotone_quantileFunction hs
  · exact OAI.IsingPerceptron.quantileFunction_mem hs
  · exact OAI.IsingPerceptron.quantileFunction_law hs

end Parisi.CascadeClassification.Proofs
