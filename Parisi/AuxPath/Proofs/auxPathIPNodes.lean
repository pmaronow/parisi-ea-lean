module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open Parisi.AuxPath.IP

private theorem nodeIndex_none_eq (n : ℕ) (f : Cascade.Branches (0 : Fin (n+1)).val) :
    nodeIndex n none = ⟨0, f⟩ := by
  have hf : f = Fin.elim0 := funext fun k => k.elim0
  show (⟨0, Fin.elim0⟩ : Σ j : Fin (n+1), Cascade.Branches j.val) = ⟨0, f⟩
  rw [hf]

private theorem cons_unpair_self (m : ℕ) (g : Fin (m+1) → ℕ) :
    Fin.cons (Nat.pair (Nat.unpair (g 0)).1 (Nat.unpair (g 0)).2) (Fin.tail g) = g := by
  rw [Nat.pair_unpair]
  exact Fin.cons_self_tail g

private theorem nodeIndex_succ_surj (n : ℕ) (i : Fin n) (g : Fin (i.val+1) → ℕ) :
    ∃ o : Option (ℕ × ℕ × Parisi.AuxPath.IP.Prefix n), nodeIndex n o = ⟨i.succ, g⟩ := by
  refine ⟨some ((Nat.unpair (g 0)).1, (Nat.unpair (g 0)).2, ⟨i, Fin.tail g⟩), ?_⟩
  exact congrArg (Sigma.mk i.succ) (cons_unpair_self i.val g)

private theorem nodeIndex_surjective_aux (n : ℕ) : Function.Surjective (nodeIndex n) := by
  intro p
  obtain ⟨j, f⟩ := p
  exact Fin.cases
    (motive := fun j : Fin (n+1) => ∀ f : Cascade.Branches j.val,
      ∃ o, nodeIndex n o = ⟨j, f⟩)
    (fun g => ⟨none, nodeIndex_none_eq n g⟩)
    (fun i g => nodeIndex_succ_surj n i g) j f

private theorem nodeIndex_injective_aux (n : ℕ) : Function.Injective (nodeIndex n) := by
  rintro (_ | ⟨a, b, i, α⟩) (_ | ⟨a', b', i', α'⟩) h
  · rfl
  · exact absurd (congrArg Sigma.fst h) (Fin.succ_ne_zero i').symm
  · exact absurd (congrArg Sigma.fst h) (Fin.succ_ne_zero i)
  · have h' : (⟨i.succ, Fin.cons (Nat.pair a b) α⟩ : Σ j : Fin (n+1), Cascade.Branches j.val)
        = ⟨i'.succ, Fin.cons (Nat.pair a' b') α'⟩ := h
    obtain ⟨hi, hs⟩ := Sigma.mk.inj_iff.mp h'
    have hii : i = i' := Fin.succ_injective _ hi
    subst hii
    have hs' := eq_of_heq hs
    have e0 : Nat.pair a b = Nat.pair a' b' := by
      have := congrFun hs' (0 : Fin (i.val+1))
      simpa using this
    have e1 : α = α' := by
      funext k
      have := congrFun hs' k.succ
      simpa using this
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp e0
    subst e1
    rfl

public theorem auxPathIPNodes : Parisi.auxPathIPNodesStatement := by
  intro n
  exact ⟨nodeIndex_injective_aux n, nodeIndex_surjective_aux n⟩

end Parisi.AuxPath.Proofs
