module
public import Parisi.Quenched.Statements.Transfer
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace Parisi.Quenched.Proofs

open MeasureTheory

private theorem signed_compactSpace : CompactSpace Signed :=
  isCompact_iff_compactSpace.mp isCompact_Icc

public theorem QuenchedTupleSpace : Parisi.QuenchedTupleSpaceStatement := by
  intro weak k
  have hS : CompactSpace Signed := signed_compactSpace
  have hB : BorelSpace (Law Signed) := (weak.1 Signed).1
  have hC : CompactSpace (Law Signed) := inferInstance
  have hSC : SecondCountableTopology (Law Signed) := inferInstance
  exact ⟨inferInstance, inferInstance⟩

end Parisi.Quenched.Proofs

namespace Parisi

public theorem QuenchedTupleSpace : QuenchedTupleSpaceStatement :=
  Quenched.Proofs.QuenchedTupleSpace

end Parisi
