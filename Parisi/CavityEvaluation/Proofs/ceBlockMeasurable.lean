module
public import Parisi.CavityEvaluation.Statements.Transfer

namespace Parisi.CavityEvaluation.Proofs

open MeasureTheory ProbabilityTheory

private lemma measurable_readout_coords (n : ℕ) :
    Measurable (fun y : EuclideanSpace ℝ (Fin n) => fun i : Fin n => y i) := by
  fun_prop

private lemma measurable_covariance (p : Parisi.Parameters) (n : ℕ) {C : ℝ} :
    Measurable (fun R : Parisi.Overlaps C =>
      (Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val)) := by
  refine Matrix.measurable_iff.2 fun i j => ?_
  simp only [Matrix.of_apply]
  fun_prop

public theorem ceBlockMeasurable : Parisi.ceBlockMeasurableStatement := by
  unfold Parisi.ceBlockMeasurableStatement
  intro p n C
  show Measurable fun R : Parisi.Overlaps C =>
    (Parisi.Cascade.blockNormal p R n).map (fun y : EuclideanSpace ℝ (Fin n) => fun i : Fin n => y i)
  have hM := measurable_covariance (C := C) p n
  have hN : Measurable fun R : Parisi.Overlaps C =>
      ((0 : EuclideanSpace ℝ (Fin n)), Matrix.of fun i j : Fin n => p.t * (R i.val j.val).val) :=
    measurable_const.prodMk hM
  have hG : Measurable fun R : Parisi.Overlaps C => Parisi.Cascade.blockNormal p R n :=
    (measurable_multivariateGaussian (ι := Fin n)).comp hN
  exact (Measure.measurable_map _ (measurable_readout_coords n)).comp hG

end Parisi.CavityEvaluation.Proofs
