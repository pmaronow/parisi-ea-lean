module
public import Parisi.TorusSpectrum.Statements.Rank

namespace Parisi.TorusSpectrum.Proofs

private lemma tsEta_rpow_sq (x : ℝ) (hx : 0 < x) :
    (x ^ ((-1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  rw [show ((-1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma tsEta_main (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ x ^ ((-1 : ℝ) / 2) * Real.log x ^ 3 ∧
      x * (x ^ ((-1 : ℝ) / 2) * Real.log x ^ 3) ^ 2 = Real.log x ^ 6 := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hr : 0 ≤ x ^ ((-1 : ℝ) / 2) := Real.rpow_nonneg hx0.le _
  have hsq := tsEta_rpow_sq x hx0
  constructor
  · exact mul_nonneg hr (pow_nonneg hlog 3)
  · rw [mul_pow, hsq, show (Real.log x ^ 3) ^ 2 = Real.log x ^ 6 by ring,
      ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]

public theorem TSEtaSquare : Parisi.TSEtaSquareStatement := by
  unfold Parisi.TSEtaSquareStatement
  intro d
  have h1n : 1 ≤ d.val := by
    have := PNat.pos d
    omega
  have h1 : (1 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h1n
  unfold Parisi.Spatial.eta
  exact tsEta_main _ h1

end Parisi.TorusSpectrum.Proofs
