module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

private theorem tayJRows_labels_aux (t : ℝ) (n : ℕ) (a : ℝ × (ℕ × ℕ))
    (ha : a ∈ Parisi.tayJRows t n) :
    a.2.1 < n+2 ∧ a.2.2 < n+2 ∧ a.2.1 ≠ a.2.2 := by
  unfold Parisi.tayJRows at ha
  rcases List.mem_append.1 ha with h | h
  · rcases List.mem_append.1 h with h | h
    ·
      obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [Finset.mem_toList, Finset.mem_range] at hb hc
      show c < n+2 ∧ b < n+2 ∧ c ≠ b
      exact ⟨by omega, by omega, by omega⟩
    ·
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      rw [Finset.mem_toList, Finset.mem_range] at hc
      show c < n+2 ∧ n < n+2 ∧ c ≠ n
      exact ⟨by omega, by omega, by omega⟩
  ·
    rw [List.mem_singleton] at h
    subst h
    show n < n+2 ∧ n+1 < n+2 ∧ n ≠ n+1
    exact ⟨by omega, by omega, by omega⟩

public theorem TayJRowLabels : Parisi.TayJRowLabelsStatement := by
  intro t n a ha
  exact tayJRows_labels_aux t n a ha

end Parisi.TaylorExpansion.Proofs
