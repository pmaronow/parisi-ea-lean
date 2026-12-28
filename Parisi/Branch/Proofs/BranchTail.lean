module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

open Parisi Parisi.Branch

theorem other_avg_eq (X : Type) [Fintype X] (n : ℕ) (w M : X → ℝ) (j : Fin n)
    (hj : avg (mass (n := n) w) (fun u => M (u j)) = avg w M) :
    avg (mass (n := n) w) (fun u => other M u j) =
      if j.val = 0 then 0 else avg w M := by
  by_cases h : j.val = 0
  · simp [h, avg, other]
  · simpa [other, h] using hj

public theorem BranchTail : Parisi.BranchTailStatement := by
  unfold Parisi.BranchTailStatement
  intro X inst n w M hn hmarg
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hsum : avg (mass (n := k + 1) w) (tail M) =
      ∑ j : Fin (k + 1), avg (mass (n := k + 1) w) (fun u => other M u j) := by
    simp only [avg, tail, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum, Finset.sum_congr rfl (fun j _ => other_avg_eq X (k + 1) w M j (hmarg j))]
  rw [Fin.sum_univ_succ]
  have hterm : ∀ i : Fin k,
      (if (i.succ : Fin (k + 1)).val = 0 then (0 : ℝ) else avg w M) = avg w M := by
    intro i
    simp
  simp only [Fin.val_zero, ite_true, zero_add]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Parisi.Branch.Proofs
