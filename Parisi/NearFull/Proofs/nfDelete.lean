module
public import Parisi.NearFull.Statements.Transfer

namespace Parisi.NearFull.Proofs

open Parisi Parisi.Local

private def deleteFwd {U W V : Type} (e : U ⊕ W ≃ V) (i : U) :
    Outside i ⊕ W → Outside (nfLeft e i)
  | Sum.inl a => ⟨nfLeft e a.val, fun h => a.property ((nfLeft e).injective h)⟩
  | Sum.inr k => ⟨nfRight e k, fun h => by
      have h' : e (Sum.inr k) = e (Sum.inl i) := h
      cases e.injective h'⟩

private theorem deleteFwd_injective {U W V : Type} (e : U ⊕ W ≃ V) (i : U) :
    Function.Injective (deleteFwd e i) := by
  rintro (a | k) (b | l) h
  · have h1 : nfLeft e a.val = nfLeft e b.val := congrArg Subtype.val h
    exact congrArg Sum.inl (Subtype.ext ((nfLeft e).injective h1))
  · have h1 : e (Sum.inl a.val) = e (Sum.inr l) := congrArg Subtype.val h
    cases e.injective h1
  · have h1 : e (Sum.inr k) = e (Sum.inl b.val) := congrArg Subtype.val h
    cases e.injective h1
  · have h1 : e (Sum.inr k) = e (Sum.inr l) := congrArg Subtype.val h
    exact congrArg Sum.inr (Sum.inr.inj (e.injective h1))

private theorem deleteFwd_surjective {U W V : Type} (e : U ⊕ W ≃ V) (i : U) :
    Function.Surjective (deleteFwd e i) := by
  rintro ⟨v, hv⟩
  obtain ⟨x, rfl⟩ := e.surjective v
  cases x with
  | inl j =>
    have hj : j ≠ i := fun h => hv (by subst h; rfl)
    exact ⟨Sum.inl ⟨j, hj⟩, Subtype.ext rfl⟩
  | inr k =>
    exact ⟨Sum.inr k, Subtype.ext rfl⟩

private noncomputable def deleteEquiv {U W V : Type} (e : U ⊕ W ≃ V) (i : U) :
    Outside i ⊕ W ≃ Outside (nfLeft e i) :=
  Equiv.ofBijective (deleteFwd e i) ⟨deleteFwd_injective e i, deleteFwd_surjective e i⟩

private theorem deleteEquiv_block {U W V : Type}
    (e : U ⊕ W ≃ V) (i : U) (A : Profile U) (B : Profile V) (hB : nfBlock e A B) :
    nfBlock (deleteEquiv e i) (cavityProfile A i) (cavityProfile B (nfLeft e i)) := by
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    exact h1 a.val b.val
  · intro k j
    exact h2 k j.val
  · intro x k
    exact h3 x.val k

public theorem nfDelete : Parisi.nfDeleteStatement := by
  unfold Parisi.nfDeleteStatement
  intro U W V e A B hB i
  exact ⟨deleteEquiv e i, deleteEquiv_block e i A B hB⟩

end Parisi.NearFull.Proofs
