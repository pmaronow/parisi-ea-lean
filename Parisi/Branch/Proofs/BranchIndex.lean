module
public import Parisi.Branch.Statements.Split

namespace Parisi.Branch.Proofs

open Parisi.Local

variable {V : Type}

private theorem index_vertex (i : V) (j : Outside i) :
    index i (Sum.inl (Sum.inl j)) = Sum.inl j.val := rfl

private theorem index_old (i : V) (e : Edge (Outside i)) :
    index i (Sum.inl (Sum.inr e)) = Sum.inr (oldEdge i e) := rfl

private theorem index_new (i : V) (j : Outside i) :
    index i (Sum.inr (Sum.inl j)) = Sum.inr (newEdge i j) := rfl

private theorem index_unit (i : V) (u : Unit) :
    index i (Sum.inr (Sum.inr u)) = Sum.inl i := rfl

private theorem index_injective (i : V)
    (hb : Function.Bijective (Sum.elim (oldEdge i) (newEdge i))) :
    Function.Injective (index i) := by
  have hinj := hb.1
  rintro ((j | e) | (j | u)) ((j' | e') | (j' | u')) hxy
  ·
    rw [index_vertex, index_vertex] at hxy
    have h := Sum.inl.inj hxy
    have hj : j = j' := Subtype.ext h
    rw [hj]
  ·
    rw [index_vertex, index_old] at hxy
    cases hxy
  ·
    rw [index_vertex, index_new] at hxy
    cases hxy
  ·
    rw [index_vertex, index_unit] at hxy
    exact absurd (Sum.inl.inj hxy) j.property
  ·
    rw [index_old, index_vertex] at hxy
    cases hxy
  ·
    rw [index_old, index_old] at hxy
    have h1 : oldEdge i e = oldEdge i e' := Sum.inr.inj hxy
    have h2 : (Sum.inl e : Edge (Outside i) ⊕ Outside i) = Sum.inl e' :=
      hinj (by rw [Sum.elim_inl, Sum.elim_inl]; exact h1)
    rw [Sum.inl.inj h2]
  ·
    rw [index_old, index_new] at hxy
    have h1 : oldEdge i e = newEdge i j' := Sum.inr.inj hxy
    have h2 : (Sum.inl e : Edge (Outside i) ⊕ Outside i) = Sum.inr j' :=
      hinj (by rw [Sum.elim_inl, Sum.elim_inr]; exact h1)
    cases h2
  ·
    rw [index_old, index_unit] at hxy
    cases hxy
  ·
    rw [index_new, index_vertex] at hxy
    cases hxy
  ·
    rw [index_new, index_old] at hxy
    have h1 : newEdge i j = oldEdge i e' := Sum.inr.inj hxy
    have h2 : (Sum.inr j : Edge (Outside i) ⊕ Outside i) = Sum.inl e' :=
      hinj (by rw [Sum.elim_inr, Sum.elim_inl]; exact h1)
    cases h2
  ·
    rw [index_new, index_new] at hxy
    have h1 : newEdge i j = newEdge i j' := Sum.inr.inj hxy
    have h2 : (Sum.inr j : Edge (Outside i) ⊕ Outside i) = Sum.inr j' :=
      hinj (by rw [Sum.elim_inr, Sum.elim_inr]; exact h1)
    rw [Sum.inr.inj h2]
  ·
    rw [index_new, index_unit] at hxy
    cases hxy
  ·
    rw [index_unit, index_vertex] at hxy
    exact absurd (Sum.inl.inj hxy).symm j'.property
  ·
    rw [index_unit, index_old] at hxy
    cases hxy
  ·
    rw [index_unit, index_new] at hxy
    cases hxy
  ·
    rfl

private theorem index_surjective (i : V)
    (hb : Function.Bijective (Sum.elim (oldEdge i) (newEdge i))) :
    Function.Surjective (index i) := by
  rintro (v | e)
  · by_cases hv : v = i
    · exact ⟨Sum.inr (Sum.inr ()), by rw [index_unit, hv]⟩
    · exact ⟨Sum.inl (Sum.inl ⟨v, hv⟩), by rw [index_vertex]⟩
  · obtain ⟨a, ha⟩ := hb.2 e
    rcases a with e' | j
    · exact ⟨Sum.inl (Sum.inr e'), by rw [index_old]; exact congrArg Sum.inr ha⟩
    · exact ⟨Sum.inr (Sum.inl j), by rw [index_new]; exact congrArg Sum.inr ha⟩

public theorem BranchIndex : Parisi.BranchIndexStatement := by
  unfold Parisi.BranchIndexStatement
  intro V i hb
  exact ⟨index_injective i hb, index_surjective i hb⟩

end Parisi.Branch.Proofs
