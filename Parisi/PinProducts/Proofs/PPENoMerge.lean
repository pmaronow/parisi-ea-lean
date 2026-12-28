module
public import Parisi.PinProducts.Statements.Edges

namespace Parisi.PinProducts.Proofs

open Parisi

variable {d : Dim} {L : Side}

private lemma mem_total_iff {j : ℕ} {D : Fin j → Finset (Torus d L)} {x : Torus d L} :
    x ∈ PP.total D ↔ ∃ i, x ∈ D i := by
  simp only [PP.total, Finset.mem_biUnion, Finset.mem_univ, true_and]

private lemma mem_total_of_mem {j : ℕ} {D : Fin j → Finset (Torus d L)} {i : Fin j}
    {x : Torus d L} (h : x ∈ D i) : x ∈ PP.total D :=
  mem_total_iff.mpr ⟨i, h⟩

private lemma index_eq {j : ℕ} {D : Fin j → Finset (Torus d L)}
    (hD : ∀ l m, l ≠ m → Disjoint (D l) (D m)) {l m : Fin j} {x : Torus d L}
    (hl : x ∈ D l) (hm : x ∈ D m) : l = m := by
  by_contra hne
  exact Finset.disjoint_left.mp (hD l m hne) hl hm

private lemma inj_of_agree {k j : ℕ} {B : Finset (Torus d L)}
    {S T : Fin k → Finset (Torus d L)} {D : Fin j → Finset (Torus d L)}
    (hB : Parisi.Spatial.Blocks B S T) (hag : PP.E.Agree S D)
    (f : Fin k → Fin j) (hf : ∀ i, S i ⊆ D (f i)) : Function.Injective f := by
  intro i i' hii'
  by_contra hne
  obtain ⟨hdisj, x, hx, y, hy, hxy⟩ := hB.2 i i' hne
  have hxT : x ∈ PP.total S := mem_total_of_mem hx
  have hyT : y ∈ PP.total S := mem_total_of_mem hy
  have hxD : x ∈ D (f i) := hf i hx
  have hyD : y ∈ D (f i) := by
    rw [hii']
    exact hf i' hy
  have htog : PP.E.Together D x y := ⟨f i, hxD, hyD⟩
  obtain ⟨r, hxr, hyr⟩ := (hag x hxT y hyT hxy).mpr htog
  have hir : i = r := by
    by_contra h
    exact Finset.disjoint_left.mp (hB.2 i r h).1 hx hxr
  have hir' : i' = r := by
    by_contra h
    exact Finset.disjoint_left.mp (hB.2 i' r h).1 hy hyr
  exact hne (hir.trans hir'.symm)

public theorem PPENoMerge : Parisi.PPENoMergeStatement := by
  intro d L B k S T hB j D hcov hag hcont
  choose f hf using hcont
  have hinj : Function.Injective f := inj_of_agree hB hag f hf
  have hsurj : Function.Surjective f := by
    intro l
    obtain ⟨x, hx⟩ := hcov.1 l
    have hxT : x ∈ PP.total S := by
      rw [← hcov.2.2]
      exact mem_total_of_mem hx
    obtain ⟨i, hi⟩ := mem_total_iff.mp hxT
    exact ⟨i, index_eq hcov.2.1 (hf i hi) hx⟩
  obtain ⟨e, he⟩ : ∃ e : Fin k ≃ Fin j, ∀ i, e i = f i :=
    ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => rfl⟩
  refine ⟨e.symm, fun l => ?_⟩
  apply Finset.Subset.antisymm
  · intro x hx
    have hxT : x ∈ PP.total S := by
      rw [← hcov.2.2]
      exact mem_total_of_mem hx
    obtain ⟨i, hi⟩ := mem_total_iff.mp hxT
    have hfl : f i = l := index_eq hcov.2.1 (hf i hi) hx
    have hie : i = e.symm l := by
      rw [Equiv.eq_symm_apply, he]
      exact hfl
    rw [hie] at hi
    exact hi
  · intro x hx
    have hfe : f (e.symm l) = l := by
      rw [← he]
      exact e.apply_symm_apply l
    have hx' := hf (e.symm l) hx
    rw [hfe] at hx'
    exact hx'

end Parisi.PinProducts.Proofs
