module
public import Parisi.UniformLimits.Statements.BoundedSides

namespace Parisi.UniformLimits.Proofs

public theorem uniformLimitsSupBound : Parisi.uniformLimitsSupBoundStatement := by
  intro g c b ε hc hbdd
  have h3 : ((⟨3, le_rfl⟩ : Parisi.Side).val : ℝ) ≤ c := by
    show ((3 : ℕ) : ℝ) ≤ c
    exact_mod_cast hc
  have hnonneg :
      0 ≤ sSup {v : ℝ | ∃ L : Parisi.Side, (L.val : ℝ) ≤ c ∧ v = |g L - b|} :=
    le_csSup_of_le hbdd ⟨⟨3, le_rfl⟩, h3, rfl⟩ (abs_nonneg _)
  rw [sub_zero, abs_of_nonneg hnonneg]
  constructor
  · intro h
    refine csSup_le ⟨|g ⟨3, le_rfl⟩ - b|, ?_⟩ ?_
    · exact ⟨⟨3, le_rfl⟩, h3, rfl⟩
    · rintro v ⟨L, hL, rfl⟩
      exact h L hL
  · intro h L hL
    exact (le_csSup hbdd ⟨L, hL, rfl⟩).trans h

end Parisi.UniformLimits.Proofs
