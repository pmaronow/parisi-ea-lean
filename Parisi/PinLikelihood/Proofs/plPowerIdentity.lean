module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

open Parisi

private lemma pl_sqrt_eq_of_sq (a r : ℝ) (ha : 0 < a) (h : a ^ 2 + r ^ 2 = 1) :
    a = Real.sqrt (1 - r ^ 2) := by
  have h2 : 1 - r ^ 2 = a ^ 2 := by linarith
  rw [h2, Real.sqrt_sq ha.le]

private lemma pl_pow_eq (a r q : ℝ) (ha : 0 < a) (h : a ^ 2 + r ^ 2 = 1) :
    a ^ q = (1 - r ^ 2) ^ (q / 2) := by
  have hr : 0 ≤ 1 - r ^ 2 := by linarith [sq_nonneg a]
  rw [pl_sqrt_eq_of_sq a r ha h, Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
  congr 1
  ring

public theorem plPowerIdentity : Parisi.plPowerIdentityStatement := by
  intro hD a r ha har hcs hdiff hprod q z
  have key := hD a r (Parisi.plCos r) (Parisi.plSin r) hcs hdiff hprod z.1 z.2
  have hpow := pl_pow_eq a r q ha har
  simp only [Parisi.plAffine, Parisi.plSeparated, Parisi.plRotate,
    show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
  rw [Real.mul_rpow ha.le (Real.exp_pos _).le, hpow, ← Real.exp_mul]
  congr 1
  rw [← Real.exp_add]
  congr 1
  linear_combination (q / 2) * key

end Parisi.PinLikelihood.Proofs
