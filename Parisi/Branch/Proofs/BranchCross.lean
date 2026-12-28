module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

private theorem branchCross_aux (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∀ f : Fin n → ℝ, (∀ j, 0 ≤ f j) →
      1 + s * (∑ j, f j) ≤ ∏ j, (1 + s * f j) := by
  induction n with
  | zero =>
      intro f _
      simp
  | succ n ih =>
      intro f hf
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      have hih :
          1 + s * (∑ j : Fin n, f j.succ) ≤
            ∏ j : Fin n, (1 + s * f j.succ) :=
        ih (fun j => f j.succ) (fun j => hf j.succ)
      have hsum : 0 ≤ ∑ j : Fin n, f j.succ :=
        Finset.sum_nonneg fun j _ => hf j.succ
      have hfactor : 0 ≤ 1 + s * f 0 := by
        have hprod := mul_nonneg hs (hf 0)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hih hfactor
      have hcross : 0 ≤ s * s * (f 0 * ∑ j : Fin n, f j.succ) :=
        mul_nonneg (mul_nonneg hs hs) (mul_nonneg (hf 0) hsum)
      nlinarith [hmul, hcross]

public theorem BranchCross : Parisi.BranchCrossStatement := by
  intro n f s hf hs
  exact branchCross_aux s hs n f hf

end Parisi.Branch.Proofs
