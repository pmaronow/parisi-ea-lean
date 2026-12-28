module
public import Parisi.AuxKernel.Statements.Forest

namespace Parisi.AuxKernel.Proofs

open Parisi Parisi.Cascade

private lemma parentPath_succ_cons {r : ℕ} (α : Branches (r+1)) (i : Fin r) :
    parentPath α i.succ = Fin.cons (α 0) (parentPath (Fin.tail α) i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · rfl

private lemma parentPath_zero {r : ℕ} (α : Branches (r+1)) :
    parentPath α 0 = fun _ => 0 := by
  funext j
  exact absurd j.2 (by simp)

private lemma leafMass_factor {r : ℕ} (m : Fin (r+1) → ℝ) (ω : Forest (r+1))
    (α : Branches (r+1)) :
    leafMass m ω α = jump (ω 0 (parentPath α 0)) (α 0) *
      leafMass (Fin.tail m)
        (fun (i : Fin r) (β : Branches i.val) => ω i.succ (Fin.cons (α 0) β)) (Fin.tail α) := by
  unfold leafMass
  rw [Fin.prod_univ_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [parentPath_succ_cons]
  rfl

private lemma akChildren_eq {r : ℕ} (ω : Forest (r+1)) (α : Branches (r+1)) :
    akChildren (akSplit ω).2 (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2 =
      (fun (i : Fin r) (β : Branches i.val) => ω i.succ (Fin.cons (α 0) β)) := by
  funext i β
  simp only [akChildren, akSplit, Nat.pair_unpair]

public theorem AKMassStep : Parisi.AKMassStepStatement := by
  intro r m ω α
  rw [leafMass_factor m ω α, akChildren_eq ω α]
  congr 1
  rw [parentPath_zero α]
  rfl

end Parisi.AuxKernel.Proofs
