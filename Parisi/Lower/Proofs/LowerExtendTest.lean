module
public import Parisi.Lower.Statements.Topology
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.Prokhorov

namespace Parisi.Lower.Proofs

open MeasureTheory Set Topology

private instance instBorelOverlapsExtend (C : ℝ) : BorelSpace (Parisi.Overlaps C) :=
  Pi.borelSpace

private instance instCompactLawExtend (C : ℝ) : CompactSpace (Parisi.Law (Parisi.Overlaps C)) :=
  inferInstance

private instance instNormalLawExtend (C : ℝ) : NormalSpace (Parisi.Law (Parisi.Overlaps C)) :=
  inferInstance

public theorem LowerExtendTest : Parisi.LowerExtendTestStatement := by
  intro C g hclosed hcont
  have hcont' : Continuous
      ({P : Parisi.Law (Parisi.Overlaps C.val) | Parisi.GramLaw P}.domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  let h : C({P : Parisi.Law (Parisi.Overlaps C.val) | Parisi.GramLaw P}, ℝ) :=
    ⟨_, hcont'⟩
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hclosed h
  refine ⟨f, fun P hP => ?_⟩
  have key := congrArg (fun k : C({P : Parisi.Law (Parisi.Overlaps C.val) | Parisi.GramLaw P}, ℝ) =>
    k ⟨P, hP⟩) hf
  exact key

end Parisi.Lower.Proofs
