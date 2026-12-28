module
public import Parisi.PoissonWeights.Statements.Moments

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory

public theorem LogAdapter : Parisi.PoissonWeights.LogAdapterStatement := by
  intro r m hb hmp htot
  have hint := OAI.IsingPerceptron.rawCascade_total_log_square r (Parisi.PoissonWeights.pad m) hb
  have hcomp := hmp.integrable_comp_of_integrable hint
  refine hcomp.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, htot ω]

end Parisi.PoissonWeights.Proofs
