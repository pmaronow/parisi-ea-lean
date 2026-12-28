module
public import Parisi.SwapRemainder.Statements.Law

public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

theorem sRMarked_of_mixture (hf : SRFiberStatement) (hi : SRInnerStatement)
    (hk : SRKernelAtomStatement) (hm : SRMixStatement) (hp : SRFixedPairStatement) :
    SRMarkedStatement := by
  intro hr p d L i ha K
  let G := (auxSpin p K (amp d L i ∅)).conditionPlus ∅
  have hG : Measurable G := (ha.2.2.2.2.2.1 K (amp d L i ∅) ∅).1
  let P := fun ω => replicas (G ω)
  have hP : Measurable P := (hr.1 _).1.comp hG
  let _ : IsProbabilityMeasure (ambient d L) := by
    unfold ambient treeLaw Cascade.markedLaw
    infer_instance
  constructor
  · exact (hm _ (ambient d L) d L P
      (fun n z => (hk _ _ d L P hP _ (hf d L n z).1).2.1)
      (fun n ω U hU => (hi d L n (P ω) (fun z => (hf d L n z).1) U hU).2)).2
  · intro a b hab f
    change (∫ ω, ∫ σ, f (σ a) (σ b) ∂(P ω).toMeasure ∂ambient d L) =
      ∫ ω, ∫ σ, f (σ 0) (σ 1) ∂(P ω).toMeasure ∂ambient d L
    exact congrArg (fun g : Env d L → ℝ => ∫ ω, g ω ∂ambient d L)
      (funext fun ω => hp hr d L (G ω) a b hab f)

theorem sRLaw_of_marked (hm : SRMarkedStatement) : SRLawStatement := by
  intro hr p d L i ha
  exact ⟨(hm hr p d L i ha (torusK d L)).1,
    fun x s θ => hm hr p d L i ha (swappedProfile x s θ)⟩

end Parisi
