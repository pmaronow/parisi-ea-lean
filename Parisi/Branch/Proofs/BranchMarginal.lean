module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

private lemma avg_const_one {X : Type} [Fintype X] (w : X → ℝ) (hw : prob w) :
    avg w (fun _ => 1) = 1 := by
  unfold avg
  simpa using hw.2

public theorem BranchMarginal : Parisi.BranchMarginalStatement := by
  intro X _ n w hw hprod j M
  have h := hprod (fun k x => if k = j then M x else 1)
  have e : (fun u : Fin n → X => M (u j)) =
      (fun u : Fin n → X => ∏ k, (fun x : X => if k = j then M x else 1) (u k)) := by
    funext u
    simp
  have key : avg (mass (n := n) w) (fun u => M (u j)) =
      ∏ k : Fin n, avg w (fun x : X => if k = j then M x else 1) := by
    rw [e]
    exact h
  have h2 : ∀ k : Fin n, avg w (fun x : X => if k = j then M x else 1) =
      if k = j then avg w M else 1 := by
    intro k
    by_cases hk : k = j
    · simp [hk, avg]
    · simp [hk, avg_const_one w hw]
  rw [key]
  simp [h2]

end Parisi.Branch.Proofs
