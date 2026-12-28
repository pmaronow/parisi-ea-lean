module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

public theorem TayJJoinLabels : Parisi.TayJJoinLabelsStatement := by
  intro n m V hV a ha
  have hV' : ∀ j : ℕ, ∀ w ∈ V j, w.2.length = j ∧
      ∀ z ∈ w.2, z.1 < n + 2*j ∧ z.2 < n + 2*j ∧ z.1 ≠ z.2 := by
    intro j
    have h := hV j
    unfold Parisi.tayJShape at h
    exact h
  simp only [Parisi.tayJJoin, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_range] at ha
  obtain ⟨l, hl, w, hw, rfl⟩ := ha
  obtain ⟨hlen, hb⟩ := hV' (l+1) w hw
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hlen]; omega
  · rw [hlen]; omega
  · intro z hz
    obtain ⟨h1, h2, h3⟩ := hb z hz
    exact ⟨by omega, by omega, h3⟩
