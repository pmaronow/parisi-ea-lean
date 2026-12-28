module
public import Parisi.CascadeSamples.Statements.Forest

namespace Parisi.CascadeSamples.Proofs

open Parisi.Cascade

private lemma parentPath_succ_eq {r : ℕ} (α : Branches (r+1)) (i : Fin r) :
    parentPath α i.succ = Fin.cons (α 0) (parentPath (Fin.tail α) i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.cons_zero]
    rfl
  · rw [Fin.cons_succ]
    rfl

private lemma parentPath_zero_eq {r : ℕ} (α : Branches (r+1)) :
    parentPath α 0 = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

public theorem BranchStep : Parisi.CascadeSamples.BranchStepStatement := by
  intro r m ω α
  unfold leafMass
  rw [Fin.prod_univ_succ, parentPath_zero_eq]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [parentPath_succ_eq]
  rfl

end Parisi.CascadeSamples.Proofs
