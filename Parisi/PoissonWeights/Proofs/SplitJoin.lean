module
public import Parisi.PoissonWeights.Statements.Forest

@[expose] public section
noncomputable section
open Parisi.Cascade
namespace Parisi.PoissonWeights.Proofs

private theorem rootCloud_joinForest_eq (r : ℕ) (e : Cloud) (f : ℕ → ℕ → Forest r) :
    rootCloud (joinForest r e f) = e := by
  simp only [rootCloud, joinForest, Fin.cases_zero]

private theorem joinForest_succ_cons (r : ℕ) (e : Cloud) (f : ℕ → ℕ → Forest r)
    (n k : ℕ) (i : Fin r) (β : Branches i.val) :
    joinForest r e f i.succ (Fin.cons (Nat.pair n k) β) = f n k i β := by
  have h : joinForest r e f i.succ (Fin.cons (Nat.pair n k) β) =
      f (Nat.unpair (Nat.pair n k)).1 (Nat.unpair (Nat.pair n k)).2 i β := rfl
  rw [h, Nat.unpair_pair]

private theorem below_joinForest_eq (r : ℕ) (e : Cloud) (f : ℕ → ℕ → Forest r) :
    below (joinForest r e f) = f := by
  funext n k i β
  exact joinForest_succ_cons r e f n k i β

public theorem SplitJoin : Parisi.PoissonWeights.SplitJoinStatement := by
  intro r e f
  exact ⟨rootCloud_joinForest_eq r e f, below_joinForest_eq r e f⟩

end Parisi.PoissonWeights.Proofs
