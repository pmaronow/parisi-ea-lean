module
public import Parisi.Regression.Statements.Sampling
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace Parisi.Regression.Proofs

open MeasureTheory ProbabilityTheory

private noncomputable def replicaKernel {X V : Type} [MeasurableSpace X]
    (G : X → Parisi.Law (Parisi.Spin V))
    (hG : Measurable (fun x => Parisi.replicas (G x))) :
    ProbabilityTheory.Kernel X (ℕ → Parisi.Spin V) :=
  ⟨fun x => (Parisi.replicas (G x)).toMeasure, measurable_subtype_coe.comp hG⟩

private instance replicaKernel_isMarkov {X V : Type} [MeasurableSpace X]
    (G : X → Parisi.Law (Parisi.Spin V))
    (hG : Measurable (fun x => Parisi.replicas (G x))) :
    IsMarkovKernel (replicaKernel G hG) :=
  ⟨fun x => Subtype.property (Parisi.replicas (G x))⟩

private lemma regJoint_eq_compProd {X V : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (G : X → Parisi.Law (Parisi.Spin V))
    (hG : Measurable (fun x => Parisi.replicas (G x)))
    (hT : Measurable (Parisi.regTagged G)) :
    Parisi.regJoint μ G = μ ⊗ₘ replicaKernel G hG := by
  ext s hs
  rw [Parisi.regJoint, Measure.bind_apply hs hT.aemeasurable, Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  rw [Parisi.regTagged]
  exact Measure.map_apply measurable_prodMk_left hs

public theorem RegIntegration : Parisi.RegIntegrationStatement := by
  intro X V _ μ hμ G hG hG2 hT
  have hJ := regJoint_eq_compProd μ G hG2 hT
  have := replicaKernel_isMarkov G hG2
  unfold Parisi.regSampling
  rw [hJ]
  refine ⟨hG, hG2, hT, ?_, ?_, ?_⟩
  · exact ⟨by rw [Measure.compProd_apply_univ, measure_univ]⟩
  · intro f hf
    exact Measure.lintegral_compProd hf
  · intro E _ _ _ f hf
    have hA : AEStronglyMeasurable f (μ ⊗ₘ replicaKernel G hG2) :=
      hf.aestronglyMeasurable
    exact ⟨Measure.integrable_compProd_iff hA, fun hint => Measure.integral_compProd hint⟩

end Parisi.Regression.Proofs
