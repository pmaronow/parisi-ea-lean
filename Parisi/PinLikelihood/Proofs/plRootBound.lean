module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

private lemma one_le_mul_one_add_two_mul (x : ℝ) (hx0 : 0 ≤ x) (hxh : x ≤ 1/2) :
    1 ≤ (1 - x) * (1 + 2 * x) := by
  nlinarith [mul_nonneg hx0 (show (0:ℝ) ≤ 1 - 2 * x by linarith)]

private lemma one_le_sub_mul_exp_mul_exp (x : ℝ) (hx0 : 0 ≤ x) (hxh : x ≤ 1/2) :
    1 ≤ (1 - x) * (Real.exp x * Real.exp x) := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have h2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have h3 : (1 - x) * (1 + 2 * x) ≤ (1 - x) * Real.exp (2 * x) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h4 := one_le_mul_one_add_two_mul x hx0 hxh
  rw [h2] at h3
  linarith

public theorem plRootBound : Parisi.plRootBoundStatement := by
  unfold Parisi.plRootBoundStatement
  intro x hx0 hxh
  have hpos : 0 < 1 - x := by linarith
  have hs2 : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hpos.le
  have hs : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hpos
  have he : 0 < Real.exp x := Real.exp_pos x
  have key := one_le_sub_mul_exp_mul_exp x hx0 hxh
  rw [div_le_iff₀ hs]
  have hes : 0 ≤ Real.exp x * Real.sqrt (1 - x) := (mul_pos he hs).le
  have hsq : 1 ≤ (Real.exp x * Real.sqrt (1 - x)) ^ 2 := by
    have e2 : (Real.exp x * Real.sqrt (1 - x)) ^ 2
        = (1 - x) * (Real.exp x * Real.exp x) := by
      rw [mul_pow, hs2]
      ring
    rw [e2]
    exact key
  nlinarith [hsq, hes]

end Parisi.PinLikelihood.Proofs
