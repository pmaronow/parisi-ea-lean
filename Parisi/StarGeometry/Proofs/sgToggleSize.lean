module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

open Parisi

private theorem sgToggle_of_mem_B {d : Dim} {L : Side} {B T : Finset (Torus d L)} {k : ℕ}
    {z : Torus d L} (hT : sgTarget B k T) (hz : z ∈ B) :
    sgTarget B (k+1) (sgToggle B T z) := by
  obtain ⟨hsub, hdisj, hcard⟩ := hT
  unfold sgToggle
  simp only [hz, ↓reduceIte]
  exact ⟨hsub, hdisj, by omega⟩

private theorem sgToggle_of_mem_T {d : Dim} {L : Side} {B T : Finset (Torus d L)} {k : ℕ}
    {z : Torus d L} (hT : sgTarget B k T) (hzB : z ∉ B) (hzT : z ∈ T) :
    sgTarget B (k+1) (sgToggle B T z) := by
  obtain ⟨hsub, hdisj, hcard⟩ := hT
  unfold sgToggle
  simp only [hzB, hzT, ↓reduceIte]
  refine ⟨(Finset.erase_subset z T).trans hsub,
    Finset.disjoint_of_subset_left (Finset.erase_subset z T) hdisj, ?_⟩
  exact Finset.card_erase_le.trans (by omega)

private theorem sgToggle_insert {d : Dim} {L : Side} {B T : Finset (Torus d L)} {k : ℕ}
    {z : Torus d L} (hT : sgTarget B k T) (hz : z ∈ sgNeighbors d L) (hzB : z ∉ B)
    (hzT : z ∉ T) : sgTarget B (k+1) (sgToggle B T z) := by
  obtain ⟨hsub, hdisj, hcard⟩ := hT
  unfold sgToggle
  simp only [hzB, hzT, ↓reduceIte]
  refine ⟨Finset.insert_subset hz hsub, ?_, ?_⟩
  · rw [Finset.disjoint_insert_left]
    exact ⟨hzB, hdisj⟩
  · exact (Finset.card_insert_le z T).trans (by omega)

public theorem sgToggleSize : Parisi.sgToggleSizeStatement := by
  intro d L B T k z hT hz
  by_cases hzB : z ∈ B
  · exact sgToggle_of_mem_B hT hzB
  · by_cases hzT : z ∈ T
    · exact sgToggle_of_mem_T hT hzB hzT
    · exact sgToggle_insert hT hz hzB hzT

end Parisi.StarGeometry.Proofs
