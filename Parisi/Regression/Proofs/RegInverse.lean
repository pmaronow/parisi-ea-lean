module
public import Parisi.Regression.Statements.Moments

namespace Parisi.Regression.Proofs

private lemma regInv_exp_half_sq (x : ℝ) :
    Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma regInv_exp_neg_half_sq (x : ℝ) :
    Real.exp (-x / 2) * Real.exp (-x / 2) = Real.exp (-x) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma regInv_exp_half_mul_neg (x : ℝ) :
    Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
  rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]

private lemma regInv_core {I : Type} [Fintype I] (w y : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    1 ≤ (∑ i, w i * Real.exp (y i)) * (∑ i, w i * Real.exp (-y i)) := by
  have hprod : ∑ i, Real.sqrt (w i) * Real.exp (y i / 2) *
      (Real.sqrt (w i) * Real.exp (-y i / 2)) = ∑ i, w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc Real.sqrt (w i) * Real.exp (y i / 2) * (Real.sqrt (w i) * Real.exp (-y i / 2))
        = (Real.sqrt (w i) * Real.sqrt (w i)) *
            (Real.exp (y i / 2) * Real.exp (-y i / 2)) := by ring
      _ = w i := by
        rw [Real.mul_self_sqrt (hw i), regInv_exp_half_mul_neg (y i), mul_one]
  have hsqA : ∑ i, (Real.sqrt (w i) * Real.exp (y i / 2)) ^ 2 =
      ∑ i, w i * Real.exp (y i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw i), sq, regInv_exp_half_sq]
  have hsqB : ∑ i, (Real.sqrt (w i) * Real.exp (-y i / 2)) ^ 2 =
      ∑ i, w i * Real.exp (-y i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw i), sq, regInv_exp_neg_half_sq]
  have hCS : (∑ i, Real.sqrt (w i) * Real.exp (y i / 2) *
      (Real.sqrt (w i) * Real.exp (-y i / 2))) ^ 2 ≤
      (∑ i, (Real.sqrt (w i) * Real.exp (y i / 2)) ^ 2) *
        (∑ i, (Real.sqrt (w i) * Real.exp (-y i / 2)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hprod, hsum, hsqA, hsqB, one_pow] at hCS
  exact hCS

public theorem RegInverse : Parisi.RegInverseStatement := by
  unfold Parisi.RegInverseStatement
  intro I _ w y hw hsum
  exact regInv_core w y hw hsum

end Parisi.Regression.Proofs
