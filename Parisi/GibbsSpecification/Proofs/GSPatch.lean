module
public import Parisi.GibbsSpecification.Statements.Continuity

namespace Parisi.GibbsSpecification.Proofs

private lemma mem_patch_self {d : Dim} {A : Finset (Lattice d)} {x : Lattice d}
    (hx : x ∈ A) : x ∈ gsPatch A := by
  unfold gsPatch
  exact Finset.mem_union_left _ hx

private lemma mem_patch_plus {d : Dim} {A : Finset (Lattice d)} {x : Lattice d}
    (hx : x ∈ A) (i : Axis d) : x + axis i ∈ gsPatch A := by
  unfold gsPatch
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩)
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩

private lemma mem_patch_minus {d : Dim} {A : Finset (Lattice d)} {x : Lattice d}
    (hx : x ∈ A) (i : Axis d) : x - axis i ∈ gsPatch A := by
  unfold gsPatch
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩)
  exact Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private lemma localEnergy_congr {d : Dim} (p : Parameters) (ω : Disorder d (Lattice d))
    (A : Finset (Lattice d)) (f g : Spin (Lattice d))
    (h : ∀ y ∈ gsPatch A, f y = g y) :
    localEnergy p ω A f = localEnergy p ω A g := by
  unfold localEnergy
  refine Finset.sum_congr rfl fun x hx => ?_
  have h0 : f x = g x := h x (mem_patch_self hx)
  have hp : ∀ i : Axis d, f (x + axis i) = g (x + axis i) :=
    fun i => h _ (mem_patch_plus hx i)
  have hm : ∀ i : Axis d, f (x - axis i) = g (x - axis i) :=
    fun i => h _ (mem_patch_minus hx i)
  simp only [h0, hp, hm]

public theorem GSPatch : Parisi.GSPatchStatement := by
  unfold Parisi.GSPatchStatement
  intro p d A s ω σ τ h
  have hw : ∀ u : Spin A,
      localEnergy p ω A (fun x => if hx : x ∈ A then u ⟨x, hx⟩ else σ x) =
      localEnergy p ω A (fun x => if hx : x ∈ A then u ⟨x, hx⟩ else τ x) := by
    intro u
    refine localEnergy_congr p ω A _ _ fun y hy => ?_
    by_cases hA : y ∈ A
    · simp [hA]
    · simp [hA, h y hy]
  unfold specification
  simp only [hw]

end Parisi.GibbsSpecification.Proofs
