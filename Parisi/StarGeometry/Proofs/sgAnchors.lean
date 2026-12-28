module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

open Parisi

private theorem sgAnchors_nbr_iff {d : Dim} {L : Side}
    (hG : Contracts.GeometryStatement) (x y : Torus d L) :
    y ∈ (neighbors x).val ↔ torusDist x y = 1 :=
  (((hG d).2.2 L).2.2.2.1 x).2 y

private theorem sgAnchors_unit_mem {d : Dim} {L : Side} :
    Spatial.unit d L ∈ (neighbors (0 : Torus d L)).val := by
  have hmem : Spatial.unit d L ∈
      (Finset.univ.image fun i : Axis d => (0 : Torus d L) + axis i) ∪
        (Finset.univ.image fun i : Axis d => (0 : Torus d L) - axis i) :=
    Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨0, d.property⟩, Finset.mem_univ _, by simp [Spatial.unit]⟩)
  exact hmem

public theorem sgAnchors : Parisi.sgAnchorsStatement := by
  intro hG d L
  dsimp only
  refine ⟨?_, ?_⟩
  · intro x hx hx0
    have hx' : x = Spatial.unit d L := by
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hx0
      · exact Finset.mem_singleton.mp h
    rw [hx']
    exact (sgAnchors_nbr_iff hG _ _).mp sgAnchors_unit_mem
  · intro z hz
    have hz' : z ∈ (neighbors (0 : Torus d L)).val ∪ (neighbors (Spatial.unit d L)).val := hz
    rcases Finset.mem_union.mp hz' with h | h
    · exact ⟨0, Finset.mem_insert_self _ _, (sgAnchors_nbr_iff hG _ _).mp h⟩
    · exact ⟨Spatial.unit d L,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (sgAnchors_nbr_iff hG _ _).mp h⟩

end Parisi.StarGeometry.Proofs
