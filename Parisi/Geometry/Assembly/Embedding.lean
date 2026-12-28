module
public import Parisi.Geometry.Statements.Embedding

public section
namespace Parisi
open Filter

theorem geoEmbedding_of_tail (ht : GeoResidueTailStatement) : GeoEmbeddingStatement := by
  intro d A
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht d A)
  filter_upwards [eventually_ge_atTop (⟨N + 3, Nat.le_add_left 3 N⟩ : Side)] with L hL
  obtain ⟨m, hm⟩ := L
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change N + 3 ≤ k + 3 at hL
  exact hN k (Nat.le_of_add_le_add_right hL)

end Parisi
