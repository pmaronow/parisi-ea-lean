module
public import Parisi.CavityApproximation.Statements.Kernel

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory ProbabilityTheory

private lemma caRead_measurable (n : ℕ) : Measurable (Parisi.caRead (n := n)) := by
  refine Measurable.of_eval (fun i => ?_)
  exact (PiLp.continuous_apply 2 _ i).measurable

private lemma caCov_measurable (p : Parisi.Parameters) (n : ℕ) (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C => Parisi.caCov p n R) := by
  unfold Parisi.caCov
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  exact measurable_const.mul
    (measurable_subtype_coe.comp ((measurable_pi_apply j.val).comp (measurable_pi_apply i.val)))

private lemma blockNormal_measurable (p : Parisi.Parameters) (n : ℕ) (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C => Parisi.Cascade.blockNormal p R n) := by
  have h : Measurable (fun R : Parisi.Overlaps C =>
      ((0 : EuclideanSpace ℝ (Fin n)), Parisi.caCov p n R)) :=
    measurable_const.prodMk (caCov_measurable p n C)
  exact (measurable_multivariateGaussian (ι := Fin n)).comp h

private lemma blockNormal_isProb (p : Parisi.Parameters) (n : ℕ) {C : ℝ} (R : Parisi.Overlaps C) :
    IsProbabilityMeasure (Parisi.Cascade.blockNormal p R n) := by
  unfold Parisi.Cascade.blockNormal
  infer_instance

public theorem caKernelMeas : Parisi.caKernelMeasStatement := by
  unfold Parisi.caKernelMeasStatement
  intro p C n _
  have hread : Measurable (Parisi.caRead (n := n)) := caRead_measurable n
  have hblock : Measurable (fun R : Parisi.Overlaps C => Parisi.Cascade.blockNormal p R n) :=
    blockNormal_measurable p n C
  have hker : Measurable (Parisi.caKernel (C := C) p n) :=
    (Measure.measurable_map _ hread).comp hblock
  refine ⟨hread, hblock, hker, fun R => ?_⟩
  unfold Parisi.caKernel
  exact (Measure.isProbabilityMeasure_map_iff hread.aemeasurable).mpr (blockNormal_isProb p n R)

end Parisi.CavityApproximation.Proofs
