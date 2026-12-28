module
public import Parisi.NeighborPair.Statements.Averages
public import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Parisi.NeighborPair.Proofs

open MeasureTheory ProbabilityTheory

private noncomputable def replicaKernel (V : Type) (hrep : Measurable (Parisi.replicas (X := Parisi.Spin V))) :
    Kernel (Parisi.Law (Parisi.Spin V)) (ℕ → Parisi.Spin V) :=
  ⟨fun G => (Parisi.replicas G).toMeasure, measurable_subtype_coe.comp hrep⟩

public theorem npKernelMeasurable : Parisi.npKernelMeasurableStatement := by
  unfold Parisi.npKernelMeasurableStatement
  intro V F hrep hF _
  have hint : StronglyMeasurable fun G => ∫ σ, F σ ∂(replicaKernel V hrep) G :=
    StronglyMeasurable.integral_kernel (κ := replicaKernel V hrep) hF.stronglyMeasurable
  exact hint.measurable

end Parisi.NeighborPair.Proofs
