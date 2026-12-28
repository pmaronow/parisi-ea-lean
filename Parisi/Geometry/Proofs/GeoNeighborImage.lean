module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

public theorem GeoNeighborImage : Parisi.GeoNeighborImageStatement := by
  intro d L x
  ext y
  simp only [Parisi.neighbors, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨(true, i), by simp [Parisi.geoMove, hi]⟩
    · exact ⟨(false, i), by simp [Parisi.geoMove, hi]⟩
  · rintro ⟨⟨b, i⟩, h⟩
    cases b
    · exact Or.inr ⟨i, by simpa [Parisi.geoMove] using h⟩
    · exact Or.inl ⟨i, by simpa [Parisi.geoMove] using h⟩

end Parisi.Geometry.Proofs
