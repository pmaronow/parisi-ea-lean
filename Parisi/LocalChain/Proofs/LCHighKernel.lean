module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private theorem lcHigh_ambient_prob (d : Parisi.Dim) (L : Parisi.Side) :
    MeasureTheory.IsProbabilityMeasure (Parisi.Spatial.ambient d L) := by
  unfold Parisi.Spatial.ambient Parisi.Spatial.treeLaw Parisi.Cascade.markedLaw
  infer_instance

private theorem lcHigh_kernel_meas (hR : Parisi.Contracts.ReplicasStatement)
    (p : Parisi.Parameters) (d : Parisi.Dim) (L : Parisi.Side) (i : Parisi.Spatial.System)
    (hA : Parisi.Spatial.auxFacts p d L) :
    Measurable (Parisi.lcHighReplicas p d L i) := by
  have hRep : Measurable (Parisi.replicas (X := Parisi.Spin (Parisi.Torus d L))) := by
    unfold Parisi.Contracts.ReplicasStatement at hR
    exact (hR.1 (Parisi.Spin (Parisi.Torus d L))).1
  have hCond : Measurable ((Parisi.Spatial.auxSpin p (Parisi.torusK d L)
      (Parisi.Spatial.amp d L i ∅)).conditionPlus ∅) := by
    unfold Parisi.Spatial.auxFacts at hA
    exact (hA.2.2.2.2.2.1 (Parisi.torusK d L) (Parisi.Spatial.amp d L i ∅) ∅).1
  unfold Parisi.lcHighReplicas
  exact hRep.comp hCond

public theorem LCHighKernel : Parisi.LCHighKernelStatement := by
  unfold Parisi.LCHighKernelStatement
  intro hR p d L i hA
  exact ⟨lcHigh_ambient_prob d L, lcHigh_kernel_meas hR p d L i hA⟩

public theorem _root_.Parisi.LCHighKernel : Parisi.LCHighKernelStatement :=
  Parisi.LocalChain.Proofs.LCHighKernel

end Parisi.LocalChain.Proofs
