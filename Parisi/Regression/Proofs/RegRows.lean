module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

open Parisi Parisi.Local

private theorem outside_sum_eq {V : Type} [Fintype V] [DecidableEq V]
    (f : V → ℝ) (i : V) :
    ∑ j : {j : V // j ≠ i}, f j.val = ∑ j, f j - f i := by
  have h := Finset.sum_erase_eq_sub (f := f) (Finset.mem_univ i)
  rw [← h]
  exact (Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp) f).symm

public theorem RegRows : Parisi.RegRowsStatement := by
  unfold Parisi.RegRowsStatement
  intro p C s
  unfold Parisi.regRowFacts
  have hnn : ∀ j, 0 ≤ s.D.K s.i j := fun j => s.D.valid.2.1 s.i j
  have hdiag : s.D.K s.i s.i = 0 := s.D.valid.2.2 s.i
  have hrow_nn : 0 ≤ Parisi.regRow s := by
    unfold Parisi.regRow Parisi.Local.row
    exact Finset.sum_nonneg (fun j _ => hnn j)
  have hrow_le : Parisi.regRow s ≤ C.val := s.bound s.i

  have hin : ∑ j : s.U, s.D.K s.i j.val = Parisi.regRow s := by
    have h : ∑ j : s.U, s.D.K s.i j.val = ∑ j, s.D.K s.i j - s.D.K s.i s.i :=
      outside_sum_eq (fun j => s.D.K s.i j) s.i
    rw [hdiag, sub_zero] at h
    exact h

  have hsq : ∑ j : s.U, s.D.K s.i j.val ^ 2 = Parisi.regB s := by
    have h0 : s.D.K s.i s.i ^ 2 = 0 := by rw [hdiag]; norm_num
    have h : ∑ j : s.U, s.D.K s.i j.val ^ 2 = ∑ j, s.D.K s.i j ^ 2 - s.D.K s.i s.i ^ 2 :=
      outside_sum_eq (fun j => s.D.K s.i j ^ 2) s.i
    rw [h0, sub_zero] at h
    unfold Parisi.regB Parisi.Local.rowSq
    exact h
  have hsum : ∑ j : s.U, Parisi.regV p s j = p.t * Parisi.regRow s := by
    rw [← hin]
    simp only [Parisi.regV, Parisi.regK, Finset.mul_sum]
  have hsqnorm : sqNorm (Parisi.regV p s) = p.t ^ 2 * Parisi.regB s := by
    unfold sqNorm
    have e : ∀ j : s.U, Parisi.regV p s j ^ 2 = p.t ^ 2 * s.D.K s.i j.val ^ 2 := fun j => by
      unfold Parisi.regV Parisi.regK
      ring
    simp only [e]
    rw [← Finset.mul_sum, hsq]
  have hB_nn : 0 ≤ Parisi.regB s := by
    unfold Parisi.regB Parisi.Local.rowSq
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hB_le : Parisi.regB s ≤ C.val ^ 2 := by
    have h : ∑ j, s.D.K s.i j ^ 2 ≤ (∑ j, s.D.K s.i j) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => hnn j)
    have hr : (∑ j, s.D.K s.i j) ^ 2 ≤ C.val ^ 2 := by
      have e : ∑ j, s.D.K s.i j = Parisi.regRow s := rfl
      rw [e]
      nlinarith [hrow_nn, hrow_le]
    unfold Parisi.regB Parisi.Local.rowSq
    exact le_trans h hr
  refine ⟨fun j => mul_nonneg p.ht.le (hnn j.val), hsum, hsqnorm, hB_nn, hB_le, hrow_nn, hrow_le⟩

end Parisi.Regression.Proofs
