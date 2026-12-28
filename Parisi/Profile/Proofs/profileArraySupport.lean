module
public import Parisi.Profile.Statements.Arrays

namespace Parisi.Profile.Proofs

open MeasureTheory

public theorem profileArraySupport : Parisi.profileArraySupportStatement := by
  intro V _ C P w hcont hmap
  have hmeas : Measurable (Parisi.profileArray C w) := hcont.measurable
  have hclosed : IsClosed (Set.range (Parisi.profileArray C w)) :=
    (isCompact_range hcont).isClosed
  rw [hmap]
  refine (ae_map_iff hmeas.aemeasurable
    (p := fun R => R ∈ Set.range (Parisi.profileArray C w)) hclosed.measurableSet).2 ?_
  exact ae_of_all _ fun σ => ⟨σ, rfl⟩

end Parisi.Profile.Proofs
