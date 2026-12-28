module
public import Parisi.PoissonArrival.Statements.Cloud

namespace Parisi.PoissonArrival.Proofs

open MeasureTheory ProbabilityTheory
open OAI.IsingPerceptron

public theorem LabeledPush : Parisi.PoissonArrival.LabeledPushStatement := by
  unfold Parisi.PoissonArrival.LabeledPushStatement
  intro a _
  refine ⟨measurable_labeledPoissonMeasure, ?_⟩
  exact (labeledPoissonLaw_law (intensityComponents (powerIntensity a))).trans
    (poissonLaw_congr (intensityComponents_sum (powerIntensity a)))

end Parisi.PoissonArrival.Proofs
