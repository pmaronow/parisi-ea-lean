module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch Parisi.Local

variable {V : Type}

private lemma old_inj {i : V} {e f : Edge (Outside i)} (h : oldEdge i e = oldEdge i f) :
    e = f := by
  have h' : Sym2.map Subtype.val e.val = Sym2.map Subtype.val f.val := congrArg Subtype.val h
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective h')

private lemma new_inj {i : V} {j k : Outside i} (h : newEdge i j = newEdge i k) : j = k := by
  have h' : s(i, j.val) = s(i, k.val) := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Subtype.ext h2
  · exact absurd h2 j.property

private lemma old_ne {i : V} (e : Edge (Outside i)) : ∀ z ∈ (oldEdge i e).val, z ≠ i := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y =>
    intro z hz hzi
    have hz' : z ∈ s((x : V), (y : V)) := hz
    rcases Sym2.mem_iff.mp hz' with h1 | h1
    · exact x.property (h1.symm.trans hzi)
    · exact y.property (h1.symm.trans hzi)

private lemma surj_pair {i x y : V} (hxy : x ≠ y) (he : ¬ (s(x, y) : Sym2 V).IsDiag) :
    ∃ w : Edge (Outside i) ⊕ Outside i,
      Sum.elim (oldEdge i) (newEdge i) w = ⟨s(x, y), he⟩ := by
  by_cases hx : x = i
  · have hy : y ≠ i := fun h => hxy (hx.trans h.symm)
    refine ⟨Sum.inr ⟨y, hy⟩, Subtype.ext ?_⟩
    show s(i, y) = s(x, y)
    rw [hx]
  · by_cases hy : y = i
    · refine ⟨Sum.inr ⟨x, hx⟩, Subtype.ext ?_⟩
      show s(i, x) = s(x, y)
      rw [hy, Sym2.eq_swap]
    · have nd : ¬ (s((⟨x, hx⟩ : Outside i), (⟨y, hy⟩ : Outside i))).IsDiag :=
        fun h => hxy (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h))
      refine ⟨Sum.inl ⟨s((⟨x, hx⟩ : Outside i), (⟨y, hy⟩ : Outside i)), nd⟩, Subtype.ext ?_⟩
      rfl

private lemma edge_bijective (i : V) :
    Function.Bijective (Sum.elim (oldEdge i) (newEdge i)) := by
  constructor
  · rintro (a | a) (b | b) h
    · have h' : oldEdge i a = oldEdge i b := h
      exact congrArg Sum.inl (old_inj h')
    · have h' : oldEdge i a = newEdge i b := h
      have hmem : i ∈ (oldEdge i a).val := by
        rw [h']
        exact Sym2.mem_mk_left i b.val
      exact absurd rfl (old_ne a i hmem)
    · have h' : newEdge i a = oldEdge i b := h
      have hmem : i ∈ (oldEdge i b).val := by
        rw [← h']
        exact Sym2.mem_mk_left i a.val
      exact absurd rfl (old_ne b i hmem)
    · have h' : newEdge i a = newEdge i b := h
      exact congrArg Sum.inr (new_inj h')
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := fun h => he (Sym2.mk_isDiag_iff.mpr h)
      exact surj_pair hxy he

public theorem BranchEdge : Parisi.BranchEdgeStatement := by
  unfold Parisi.BranchEdgeStatement
  intro V i
  exact edge_bijective i

end Parisi.Branch.Proofs
