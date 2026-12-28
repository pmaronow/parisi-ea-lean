module
public import Parisi.PoissonWeights.Statements.Reindex

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory OAI.IsingPerceptron

private theorem forget_measurePreserving (n : ℕ) (b : ℕ → ℝ) :
    MeasurePreserving (labeledTreeForget n)
      (labeledCascadeLaw n b).toMeasure (rawCascadeLaw n b).toMeasure :=
  ⟨measurable_labeledTreeForget n, labeledCascadeLaw_forget n b⟩

public theorem ForgetAdapter : Parisi.PoissonWeights.ForgetAdapterStatement := by
  intro r m b hpack

  exact (forget_measurePreserving r b).comp hpack

end Parisi.PoissonWeights.Proofs
