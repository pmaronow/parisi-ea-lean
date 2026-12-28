module
public import Parisi.Stability.Statements.Moment

namespace Parisi.Stability.Proofs

open MeasureTheory Filter Topology

private lemma coord_continuous (C : ℝ) :
    Continuous (fun R : Parisi.Overlaps C => (R 0 1).val) :=
  continuous_subtype_val.comp ((continuous_apply 1).comp (continuous_apply 0))

private lemma coord_integrable (C : ℝ) (P : Parisi.Law (Parisi.Overlaps C)) :
    Integrable (fun R : Parisi.Overlaps C => (R 0 1).val) P.toMeasure :=
  (coord_continuous C).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma entry_continuous (C : Parisi.Local.Radius) :
    Continuous (Parisi.stabilityEntry C) := by
  let f : C(Parisi.Overlaps C.val, ℝ) := ⟨fun R => (R 0 1).val, coord_continuous C.val⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

public theorem stabilityCoordinate : Parisi.stabilityCoordinateStatement := by
  intro C
  exact ⟨coord_continuous C.val, fun P => coord_integrable C.val P, entry_continuous C⟩

end Parisi.Stability.Proofs
