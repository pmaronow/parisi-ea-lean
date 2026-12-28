module
public import Parisi.MomentBound.Statements.Transfer

namespace Parisi.MomentBound.Proofs

private lemma mbHB_exp_aux (I u : ℝ) (hI : 0 ≤ I) (hu : 1 ≤ u) :
    4 * Real.exp (I * u) ≤ (Real.exp ((I + 4) * u)) ^ 2 := by
  have hIu : 0 ≤ I * u := mul_nonneg hI (by linarith)
  have hE : 1 ≤ Real.exp (I * u) := Real.one_le_exp hIu
  have hQ : 5 ≤ Real.exp (4 * u) := by
    have := Real.add_one_le_exp (4 * u)
    linarith
  have hsplit : Real.exp ((I + 4) * u) = Real.exp (I * u) * Real.exp (4 * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h25 : 25 ≤ Real.exp (4 * u) ^ 2 := by nlinarith
  have hEE : Real.exp (I * u) ≤ Real.exp (I * u) ^ 2 := by nlinarith
  rw [hsplit, mul_pow]
  have hmul := mul_le_mul_of_nonneg_left h25 (sq_nonneg (Real.exp (I * u)))
  nlinarith [sq_nonneg (Real.exp (I * u))]

private lemma mbHB_le_of_sq_le (a b : ℝ) (hb : 0 ≤ b) (hab : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

public theorem MbHBound : Parisi.MbHBoundStatement := by
  intro I d m h hI hm hh
  have hd1 : 1 ≤ d.val := d.pos
  have hx : (1:ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hd1
  have hx0 : (0:ℝ) ≤ (d.val : ℝ) := by linarith

  have hsq : ((d.val : ℝ) ^ (-(m:ℝ)/2)) ^ 2 = (d.val : ℝ) ^ (-(m:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have hG0 : 0 ≤ (d.val : ℝ) ^ (-(m:ℝ)/2) := Real.rpow_nonneg hx0 _
  have hu : (1:ℝ) ≤ (m:ℝ) ^ 5 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  have hkey := mbHB_exp_aux I ((m:ℝ) ^ 5) hI hu
  have hh' : h ^ 2 ≤ 4 * Real.exp (I * (m:ℝ) ^ 5) * (d.val : ℝ) ^ (-(m:ℝ)) := by
    unfold Parisi.mbCost Parisi.mbFloor at hh
    exact hh
  rw [← hsq] at hh'
  unfold Parisi.mbCost
  have hPG : 0 ≤ Real.exp ((I + 4) * (m:ℝ) ^ 5) * (d.val : ℝ) ^ (-(m:ℝ)/2) :=
    mul_nonneg (Real.exp_nonneg _) hG0
  have hmul := mul_le_mul_of_nonneg_right hkey
    (sq_nonneg ((d.val : ℝ) ^ (-(m:ℝ)/2)))
  have hsq2 : h ^ 2 ≤ (Real.exp ((I + 4) * (m:ℝ) ^ 5) * (d.val : ℝ) ^ (-(m:ℝ)/2)) ^ 2 := by
    have hexp : (Real.exp ((I + 4) * (m:ℝ) ^ 5) * (d.val : ℝ) ^ (-(m:ℝ)/2)) ^ 2
        = Real.exp ((I + 4) * (m:ℝ) ^ 5) ^ 2 * ((d.val : ℝ) ^ (-(m:ℝ)/2)) ^ 2 := by
      ring
    rw [hexp]
    linarith
  exact mbHB_le_of_sq_le _ _ hPG hsq2

end Parisi.MomentBound.Proofs
