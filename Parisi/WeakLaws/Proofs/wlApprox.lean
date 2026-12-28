module
public import Parisi.WeakLaws.Statements.Density
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

namespace Parisi.WeakLaws.Proofs

private def wlMonoid {X : Type} [TopologicalSpace X] (S : Set C(X, ℝ))
    (h1 : (1 : C(X, ℝ)) ∈ S) (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    Submonoid C(X, ℝ) where
  carrier := S
  one_mem' := h1
  mul_mem' := fun {f g} hf hg => hmul f hf g hg

private theorem wlMonoid_closure {X : Type} [TopologicalSpace X] (S : Set C(X, ℝ))
    (h1 : (1 : C(X, ℝ)) ∈ S) (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    Submonoid.closure S = wlMonoid S h1 hmul := by
  have h := Submonoid.closure_eq (wlMonoid S h1 hmul)
  exact h

public theorem wlApprox : Parisi.wlApproxStatement := by
  intro X _ _ S hS f ε hε
  obtain ⟨h1, hmul, hsep⟩ := hS
  have hA : (Algebra.adjoin ℝ S).SeparatesPoints := by
    intro x y hxy
    obtain ⟨u, hu, hne⟩ := hsep x y hxy
    exact ⟨⇑u, ⟨u, Algebra.subset_adjoin hu, rfl⟩, hne⟩
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (Algebra.adjoin ℝ S) hA f ε hε
  refine ⟨(g : C(X, ℝ)), ?_, hg⟩
  have hmem : (g : C(X, ℝ)) ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ S) := g.2
  rw [Algebra.adjoin_eq_span, wlMonoid_closure S h1 hmul] at hmem
  exact hmem

end Parisi.WeakLaws.Proofs
