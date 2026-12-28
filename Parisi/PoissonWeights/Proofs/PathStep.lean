module
public import Parisi.PoissonWeights.Statements.Reindex

namespace Parisi.PoissonWeights.Proofs

open Parisi.Cascade

private theorem parentPath_succ_eq {r : ℕ} (α : Parisi.Cascade.Branches (r+1)) (j : Fin r) :
    parentPath α j.succ =
      (Fin.cons (α 0) (parentPath (Fin.tail α) j) : Parisi.Cascade.Branches (j.val+1)) := by
  funext t
  refine Fin.cases ?_ (fun s => ?_) t
  · rfl
  · rfl

private theorem root_jump {r : ℕ} (ω : Parisi.Cascade.Forest (r+1))
    (α : Parisi.Cascade.Branches (r+1)) :
    jump (ω 0 (parentPath α 0)) (α 0) = jump (rootCloud ω) (α 0) := by
  have h0 : parentPath α 0 = (Fin.elim0 : Parisi.Cascade.Branches 0) :=
    Subsingleton.elim (α := Parisi.Cascade.Branches 0) _ _
  unfold rootCloud
  rw [h0]

private theorem tail_jump_eq {r : ℕ} (ω : Parisi.Cascade.Forest (r+1))
    (α : Parisi.Cascade.Branches (r+1)) (i : Fin r) :
    jump (ω i.succ (parentPath α i.succ)) (α i.succ) =
      jump (below ω (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2 i
        (parentPath (Fin.tail α) i)) (Fin.tail α i) := by
  unfold below
  rw [Nat.pair_unpair, parentPath_succ_eq]
  rfl

private theorem path_split {r : ℕ} (m : Fin (r+1) → ℝ) (ω : Parisi.Cascade.Forest (r+1))
    (α : Parisi.Cascade.Branches (r+1)) :
    leafMass m ω α = jump (rootCloud ω) (α 0) *
      leafMass (Fin.tail m) (below ω (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2) (Fin.tail α) := by
  have hprod : ∏ i : Fin r, jump (ω i.succ (parentPath α i.succ)) (α i.succ) =
      ∏ i : Fin r, jump (below ω (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2 i
        (parentPath (Fin.tail α) i)) (Fin.tail α i) :=
    Finset.prod_congr rfl (fun i _ => tail_jump_eq ω α i)
  unfold leafMass
  rw [Fin.prod_univ_succ, root_jump, hprod]

public theorem PathStep : Parisi.PoissonWeights.PathStepStatement := by
  unfold Parisi.PoissonWeights.PathStepStatement
  intro r m ω α
  exact path_split m ω α

end Parisi.PoissonWeights.Proofs
