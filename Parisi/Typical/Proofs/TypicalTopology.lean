module
public import Parisi.Typical.Statements.Empirical
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace Parisi.Typical.Proofs

open MeasureTheory TopologicalSpace Topology

public theorem TypicalTopology : Parisi.TypicalTopologyStatement := by
  unfold Parisi.TypicalTopologyStatement
  intro hW C
  unfold Parisi.Contracts.WeakLawsStatement at hW
  obtain ⟨hLaw, -⟩ := hW

  have hBorel : BorelSpace (Parisi.Law (Parisi.Overlaps C.val)) :=
    (hLaw (Parisi.Overlaps C.val)).1

  have hCompact : CompactSpace (Parisi.Law (Parisi.Overlaps C.val)) := inferInstance
  have hMetr : MetrizableSpace (Parisi.Law (Parisi.Overlaps C.val)) := inferInstance
  have hSecond : SecondCountableTopology (Parisi.Law (Parisi.Overlaps C.val)) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Parisi.Typical.Proofs
