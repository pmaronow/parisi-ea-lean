module
public import Parisi.Chaining.Statements.Atlas

namespace Parisi.Chaining.Proofs

open MeasureTheory MathlibExt.Probability.GenericChaining

public theorem ChainingUpper : Parisi.ChainingUpperStatement := by
  intro T I _ _ _ P r hint hcen hinc
  exact integral_iSup_le_gammaTwo_toReal P.toMeasure (fun i (x : T → ℝ) => x (r i))
    (fun i => measurable_pi_apply (r i)) hint hcen hinc

end Parisi.Chaining.Proofs
