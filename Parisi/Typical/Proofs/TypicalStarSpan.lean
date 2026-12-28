module
public import Parisi.Typical.Statements.Density

namespace Parisi.Typical.Proofs

private theorem starred_range_subset (u : ℝ → C(Parisi.Signed, ℂ))
    (hstar : ∀ a, u (-a) = star (u a)) :
    star (Set.range u) ⊆ Set.range u := by
  intro x hx
  rw [Set.mem_star] at hx
  obtain ⟨a, ha⟩ := hx
  refine ⟨-a, ?_⟩
  rw [hstar a, ha, star_star]

private theorem union_star_eq (u : ℝ → C(Parisi.Signed, ℂ))
    (hstar : ∀ a, u (-a) = star (u a)) :
    Set.range u ∪ star (Set.range u) = Set.range u :=
  Set.union_eq_left.2 (starred_range_subset u hstar)

private def rangeSubmonoid (u : ℝ → C(Parisi.Signed, ℂ)) (h0 : u 0 = 1)
    (hmul : ∀ a b, u (a + b) = u a * u b) : Submonoid C(Parisi.Signed, ℂ) where
  carrier := Set.range u
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, hmul a b⟩
  one_mem' := ⟨0, h0⟩

private theorem closure_range_eq (u : ℝ → C(Parisi.Signed, ℂ)) (h0 : u 0 = 1)
    (hmul : ∀ a b, u (a + b) = u a * u b) :
    Submonoid.closure (Set.range u) = rangeSubmonoid u h0 hmul := by
  apply le_antisymm
  · exact Submonoid.closure_le.2 (fun x hx => hx)
  · intro x hx
    exact Submonoid.subset_closure hx

public theorem TypicalStarSpan : Parisi.TypicalStarSpanStatement := by
  intro u h0 hmul hstar
  rw [StarAlgebra.adjoin_eq_span, union_star_eq u hstar, closure_range_eq u h0 hmul]
  rfl

end Parisi.Typical.Proofs
