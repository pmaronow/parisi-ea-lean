module
public import Parisi.FiniteRecursion.Statements.Blocks

namespace Parisi.FiniteRecursion.Proofs

public theorem ArrayExpand : Parisi.FiniteRecursion.ArrayExpandStatement := by
  unfold Parisi.FiniteRecursion.ArrayExpandStatement
  intro rep maps kernel p r n m q s hs

  have hk : AEMeasurable (Parisi.FiniteRecursion.blockKernel p n)
      (Parisi.Cascade.sampled m q) :=
    kernel rep maps p r n m q

  have hg : AEMeasurable (fun A => Parisi.FiniteRecursion.blockKernel p n A s)
      (Parisi.Cascade.sampled m q) :=
    (MeasureTheory.Measure.measurable_coe hs).comp_aemeasurable hk

  have hleaf : Measurable (Parisi.Cascade.leafArray q) := ((maps rep).2 r q).1
  have hrep := ((maps rep).2 r q).2
  have hwAE : AEMeasurable (fun w => (Parisi.replicas w).toMeasure.map
      (Parisi.Cascade.leafArray q)) (Parisi.Cascade.weightLaw m).toMeasure :=
    hrep.aemeasurable

  have hsamp : Parisi.Cascade.sampled m q = (Parisi.Cascade.weightLaw m).toMeasure.bind
      (fun w => (Parisi.replicas w).toMeasure.map (Parisi.Cascade.leafArray q)) := rfl
  have hgBind : AEMeasurable (fun A => Parisi.FiniteRecursion.blockKernel p n A s)
      ((Parisi.Cascade.weightLaw m).toMeasure.bind
        (fun w => (Parisi.replicas w).toMeasure.map (Parisi.Cascade.leafArray q))) := by
    rw [← hsamp]
    exact hg

  have hae : ∀ᵐ w ∂(Parisi.Cascade.weightLaw m).toMeasure,
      AEMeasurable (fun A => Parisi.FiniteRecursion.blockKernel p n A s)
        ((Parisi.replicas w).toMeasure.map (Parisi.Cascade.leafArray q)) :=
    hwAE.ae_of_bind hgBind
  rw [MeasureTheory.Measure.bind_apply hs hk, hsamp,
    MeasureTheory.Measure.lintegral_bind hwAE hgBind]
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [hae] with w hw
  exact MeasureTheory.lintegral_map' hw hleaf.aemeasurable

end Parisi.FiniteRecursion.Proofs
