module
public import Parisi.RetentionIdentity.Statements.Edges

namespace Parisi.RetentionIdentity.Proofs

open Finset

private lemma riFiber_filter_diag {V : Type} [Fintype V] [DecidableEq V] (i : V) :
    (univ.filter fun x : V × V => s(x.1, x.2) = s(i, i)) = {(i, i)} := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1, h2⟩

private lemma riFiber_filter_offdiag {V : Type} [Fintype V] [DecidableEq V] (i j : V) :
    (univ.filter fun x : V × V => s(x.1, x.2) = s(i, j)) = {(i, j), (j, i)} := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
    Sym2.eq_iff]

public theorem riFiber : Parisi.riFiberStatement := by
  intro V _ _ g i j
  unfold Parisi.riFiber
  by_cases hij : i = j
  · subst hij
    rw [riFiber_filter_diag]
    simp only [↓reduceIte, Finset.sum_singleton]
  · rw [riFiber_filter_offdiag]
    simp only [hij, ↓reduceIte]
    exact Finset.sum_pair (fun h => hij (congrArg Prod.fst h))

end Parisi.RetentionIdentity.Proofs
