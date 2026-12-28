module
public import Parisi.ProfileLimit.Statements.Concentration
public import Mathlib.MeasureTheory.Measure.Prokhorov

namespace Parisi.ProfileLimit.Proofs

public theorem plimFunctionalIntegrable : Parisi.plimFunctionalIntegrableStatement := by
  intro hBorel p hcont Y
  have : BorelSpace Parisi.OrderLaw := hBorel
  have : CompactSpace Parisi.OrderLaw := inferInstance
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Parisi.ProfileLimit.Proofs
