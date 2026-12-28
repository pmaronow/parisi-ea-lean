module
public import Parisi.PoissonWeights.Statements.Forest

namespace Parisi.PoissonWeights.Proofs
open Parisi.PoissonWeights

private theorem tail_cons_pair (n : ℕ) (β : Fin (n+1) → ℕ) :
    (Fin.cons (Nat.pair (Nat.unpair (β 0)).1 (Nat.unpair (β 0)).2) (Fin.tail β) :
      Fin (n+1) → ℕ) = β := by
  rw [Nat.pair_unpair (β 0)]
  exact Fin.cons_self_tail β

public theorem JoinSplit : Parisi.PoissonWeights.JoinSplitStatement := by
  unfold Parisi.PoissonWeights.JoinSplitStatement
  intro r ω
  funext i
  induction i using Fin.cases with
  | zero =>
    funext β
    have hβ : β = (Fin.elim0 : Fin 0 → ℕ) := Subsingleton.elim (α := Fin 0 → ℕ) _ _
    subst hβ
    rfl
  | succ j =>
    funext β
    have key := tail_cons_pair j.val β
    exact congrArg (ω j.succ) key

end Parisi.PoissonWeights.Proofs
