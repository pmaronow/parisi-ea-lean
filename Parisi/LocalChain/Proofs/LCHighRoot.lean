module
public import Parisi.LocalChain.Statements.High

namespace Parisi.LocalChain.Proofs

private lemma lcHighRoot_exponent (m : ℕ) (hm : 4 ≤ m) :
    ((2 * m : ℕ) : ℝ)⁻¹ * (m : ℝ) = 1 / 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have hm' : m ≠ 0 := by omega
    exact_mod_cast hm'
  have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by
    push_cast
    ring
  have h2m0 : (2 : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hm0
  rw [h2m, inv_mul_eq_iff_eq_mul₀ h2m0]
  ring

public theorem LCHighRoot : Parisi.LCHighRootStatement := by
  intro a m ha hm
  change (a ^ ((2 * m : ℕ) : ℝ)⁻¹) ^ m = Real.sqrt a
  rw [← Real.rpow_mul_natCast ha, Real.sqrt_eq_rpow, lcHighRoot_exponent m hm]

end Parisi.LocalChain.Proofs

public theorem Parisi.LCHighRoot : Parisi.LCHighRootStatement :=
  Parisi.LocalChain.Proofs.LCHighRoot
