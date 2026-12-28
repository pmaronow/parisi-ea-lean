module
public import Parisi.Profile.Statements.Kernels

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private lemma normal_cov_measurable (p : Parisi.Parameters) (n : ℕ) (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C =>
      (Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val)) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  exact measurable_const.mul
    (measurable_subtype_coe.comp ((measurable_pi_apply j.val).comp (measurable_pi_apply i.val)))

private lemma normal_block_measurable (p : Parisi.Parameters) (n : ℕ) (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C => Parisi.Cascade.blockNormal p R n) := by
  have h : Measurable (fun R : Parisi.Overlaps C =>
      ((0 : EuclideanSpace ℝ (Fin n)),
        (Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val))) :=
    measurable_const.prodMk (normal_cov_measurable p n C)
  exact (measurable_multivariateGaussian (ι := Fin n)).comp h

private lemma normal_coord_measurable (n : ℕ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) => fun i : Fin n => y i) := by
  refine Measurable.of_eval (fun i => ?_)
  exact (PiLp.continuous_apply 2 _ i).measurable

public theorem profileNormalMeas : Parisi.profileNormalMeasStatement := by
  unfold Parisi.profileNormalMeasStatement
  intro p C n
  unfold Parisi.profileNormalKernel
  have hblock : Measurable (fun R : Parisi.Overlaps C.val =>
      Parisi.Cascade.blockNormal p R n) :=
    normal_block_measurable p n C.val
  exact (Measure.measurable_map _ (normal_coord_measurable n)).comp hblock

end Parisi.Profile.Proofs
