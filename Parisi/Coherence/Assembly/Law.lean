module
public import Parisi.Coherence.Statements.Law
public import Parisi.Core.Interface
public import Parisi.Spatial.Interface

public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts Spatial

theorem coherenceFirstIntegral_of_table
    (ht : CoherenceFirstTableStatement) (hk : CoherenceKernelIntegralStatement)
    (hr : ReplicasStatement) : CoherenceFirstIntegralStatement := by
  intro d L n F hF
  obtain ⟨hm, C, hC⟩ := ht d L n F hF
  exact ⟨hm, hk d L (hr.1 _).1 F C hm hC⟩

theorem coherenceOriginal_of_integral
    (hi : CoherenceFirstIntegralStatement) (ha : AuxKernelStatement) :
    CoherenceOriginalStatement := by
  intro p d L n F hF
  obtain ⟨hm, hin, hout⟩ := hi d L n F hF
  obtain ⟨_, _, _, _, _, hk, ho, _⟩ := ha p d L
  let K := (auxSpin p (torusK d L) (amp d L .original ∅)).conditionPlus ∅
  have hK : Measurable K := (hk _ _ _).1
  have : IsProbabilityMeasure (ambient d L) := by
    unfold ambient treeLaw Cascade.markedLaw
    infer_instance
  have h₁ := hout _ (finite p d L).toMeasure id measurable_id
  have h₂ := hout _ (ambient d L) K hK
  exact ⟨⟨hm, hin, h₁.1, h₁.2, hK, h₂⟩, ho n F hF⟩

end Parisi
