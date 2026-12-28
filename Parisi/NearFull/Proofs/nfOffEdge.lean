module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

open Parisi

private theorem nf_vertex_cases {U W V : Type} (e : U ⊕ W ≃ V) (v : V) :
    (∃ i, v = nfLeft e i) ∨ (∃ k, v = nfRight e k) := by
  obtain ⟨x, rfl⟩ := e.surjective v
  cases x with
  | inl i => exact Or.inl ⟨i, rfl⟩
  | inr k => exact Or.inr ⟨k, rfl⟩

private theorem nf_pair_zero {U W V : Type} (e : U ⊕ W ≃ V) {A : Profile U} {B : Profile V}
    (hB : nfBlock e A B) (a b : V)
    (h : (∃ k, a = nfRight e k) ∨ (∃ k, b = nfRight e k)) :
    B a b + B b a = 0 := by
  unfold nfBlock at hB
  obtain ⟨_, hR, hX⟩ := hB
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases nf_vertex_cases e b with ⟨j, rfl⟩ | ⟨k', rfl⟩
    · simp [hR k (nfLeft e j), hX (nfLeft e j) k]
    · simp [hR k (nfRight e k'), hR k' (nfRight e k)]
  · rcases nf_vertex_cases e a with ⟨j, rfl⟩ | ⟨k', rfl⟩
    · simp [hR k (nfLeft e j), hX (nfLeft e j) k]
    · simp [hR k' (nfRight e k), hR k (nfRight e k')]

public theorem nfOffEdge : Parisi.nfOffEdgeStatement := by
  intro U W V e A B hB d
  obtain ⟨s, hs⟩ := d
  revert hs
  induction s using Sym2.inductionOn with
  | hf a b =>
    intro hs hd
    by_cases hL : ∃ i j, a = nfLeft e i ∧ b = nfLeft e j
    · obtain ⟨i, j, rfl, rfl⟩ := hL
      exfalso
      apply hd
      refine Set.mem_range.mpr ⟨⟨Sym2.mk i j, fun h => hs ((Sym2.isDiag_map (nfLeft e).injective).mpr h)⟩, ?_⟩
      apply Subtype.ext
      rfl
    · have hm : (∃ k, a = nfRight e k) ∨ (∃ k, b = nfRight e k) := by
        rcases nf_vertex_cases e a with ⟨i, rfl⟩ | ha
        · rcases nf_vertex_cases e b with ⟨j, rfl⟩ | hb
          · exact (hL ⟨i, j, rfl, rfl⟩).elim
          · exact Or.inr hb
        · exact Or.inl ha
      show (B a b + B b a) / 2 = 0
      rw [nf_pair_zero e hB a b hm, zero_div]

end Parisi.NearFull.Proofs
