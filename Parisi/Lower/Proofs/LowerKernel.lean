module
public import Parisi.Lower.Statements.Blocks

namespace Parisi.Lower.Proofs

open MeasureTheory ProbabilityTheory

private lemma lowerCov_measurable (p : Parisi.Parameters) (n : ℕ) (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C =>
      (Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val)) := by
  refine Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))
  exact measurable_const.mul
    (measurable_subtype_coe.comp ((measurable_pi_apply j.val).comp (measurable_pi_apply i.val)))

private lemma lowerPair_measurable (p : Parisi.Parameters) (n : ℕ) (C : ℝ) :
    Measurable (fun R : Parisi.Overlaps C =>
      ((0 : EuclideanSpace ℝ (Fin n)),
        (Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val))) :=
  measurable_const.prodMk (lowerCov_measurable p n C)

public theorem LowerKernel : Parisi.LowerKernelStatement := by
  unfold Parisi.LowerKernelStatement
  intro p C n
  exact (measurable_multivariateGaussian (ι := Fin n)).comp (lowerPair_measurable p n C)

end Parisi.Lower.Proofs
