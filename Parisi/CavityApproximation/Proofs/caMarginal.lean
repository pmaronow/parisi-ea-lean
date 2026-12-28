module
public import Parisi.CavityApproximation.Statements.Kernel

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory ProbabilityTheory

private lemma caRead_measurable (n : ℕ) : Measurable (Parisi.caRead (n := n)) := by
  unfold Parisi.caRead
  fun_prop

public theorem caMarginal : Parisi.caMarginalStatement := by
  unfold Parisi.caMarginalStatement
  intro p C n R hR i
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := Parisi.caCov p n R) hR (i := i)
  unfold Parisi.caKernel Parisi.Cascade.blockNormal
  rw [MeasureTheory.Measure.map_map (measurable_pi_apply i) (caRead_measurable n)]
  exact hmp.map_eq

end Parisi.CavityApproximation.Proofs
