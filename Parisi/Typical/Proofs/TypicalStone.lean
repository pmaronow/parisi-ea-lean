module
public import Parisi.Typical.Statements.Density
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace Parisi.Typical.Proofs

private theorem adjoin_separatesPoints (u : ℝ → C(Signed, ℂ))
    (hu : ∀ x y : Signed, x ≠ y → ∃ ω : ℝ, u ω x ≠ u ω y) :
    (StarAlgebra.adjoin ℂ (Set.range u)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨ω, hω⟩ := hu x y hxy
  have hmem : u ω ∈ StarAlgebra.adjoin ℂ (Set.range u) :=
    StarAlgebra.subset_adjoin ℂ _ ⟨ω, rfl⟩
  exact ⟨u ω, ⟨u ω, hmem, rfl⟩, hω⟩

public theorem TypicalStone : Parisi.TypicalStoneStatement := by
  intro u hu hspan
  have htop : (StarAlgebra.adjoin ℂ (Set.range u)).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (adjoin_separatesPoints u hu)
  have hset : ((StarAlgebra.adjoin ℂ (Set.range u) : StarSubalgebra ℂ C(Signed, ℂ)) :
      Set C(Signed, ℂ)) = (Submodule.span ℂ (Set.range u) : Set C(Signed, ℂ)) :=
    congrArg SetLike.coe hspan
  intro f
  have hcl : f ∈ (StarAlgebra.adjoin ℂ (Set.range u)).topologicalClosure := by
    rw [htop]
    simp
  have hmem : f ∈ closure ((StarAlgebra.adjoin ℂ (Set.range u) : StarSubalgebra ℂ C(Signed, ℂ)) :
      Set C(Signed, ℂ)) := hcl
  rw [hset] at hmem
  exact hmem

end Parisi.Typical.Proofs
