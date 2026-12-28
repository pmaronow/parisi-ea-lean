module
public import Parisi.AuxKernel.Statements.Labels

namespace Parisi.AuxKernel.Proofs

open Parisi Parisi.Cascade

private theorem akTag_succ_eq (r : ℕ) (α : Branches (r+1)) :
    akTag (r+1) α = (Nat.unpair (α 0), akTag r (Fin.tail α)) := rfl

private theorem akTag_bijective : ∀ r : ℕ, Function.Bijective (akTag r)
  | 0 => by
    refine ⟨fun a b _ => ?_, fun y => ⟨fun i => i.elim0, ?_⟩⟩
    · funext i
      exact i.elim0
    · exact Subsingleton.elim _ _
  | r+1 => by
    have hg : Function.Bijective (akTag r) := akTag_bijective r
    refine ⟨fun α β h => ?_, fun y => ?_⟩
    · rw [akTag_succ_eq, akTag_succ_eq] at h
      obtain ⟨hu, ht⟩ := Prod.mk.inj h
      have h0 : α 0 = β 0 := by
        calc α 0 = Nat.pair (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2 :=
              (Nat.pair_unpair (α 0)).symm
          _ = Nat.pair (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2 := by
              rw [hu]
          _ = β 0 := Nat.pair_unpair (β 0)
      have h1 : Fin.tail α = Fin.tail β := hg.1 ht
      funext i
      refine Fin.cases ?_ (fun j => congrFun h1 j) i
      exact h0
    · obtain ⟨p, x⟩ := y
      obtain ⟨z, hz⟩ := hg.2 x
      refine ⟨Fin.cons (Nat.pair p.1 p.2) z, ?_⟩
      rw [akTag_succ_eq]
      simp only [Fin.cons_zero, Fin.tail_cons, Nat.unpair_pair, hz, Prod.mk.eta]

public theorem AKTag : Parisi.AKTagStatement := by
  intro r
  exact akTag_bijective r

end Parisi.AuxKernel.Proofs
