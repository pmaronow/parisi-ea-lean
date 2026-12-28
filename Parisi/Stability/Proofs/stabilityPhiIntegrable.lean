module
public import Parisi.Stability.Statements.Limit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Support

namespace Parisi.Stability.Proofs

public theorem stabilityPhiIntegrable : Parisi.stabilityPhiIntegrableStatement := by
  intro hFin hWeak p Y h
  rcases hFin with ⟨hRec, -⟩
  have hExt : ExtendsRecursion p (phi p) := (hRec p).1
  have : BorelSpace OrderLaw := (hWeak.1 UnitQ).1
  have hcont : Continuous (fun ν : OrderLaw => phi p ν h) := hExt.1 h
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Parisi.Stability.Proofs
