module
public import Parisi.NearFull.Statements.Cost

namespace Parisi.NearFull.Proofs

public theorem nfNormalize : Parisi.nfNormalizeStatement := by
  intro N m t c q a r u hN ht hq h1 h2 h3
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hqr : t * q * r ≤ t * q * ((N : ℝ) * c) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg ht.le hq)
  have hu : t * (2 * u) ≤ t * (2 * (((N : ℝ) - m) * c)) :=
    mul_le_mul_of_nonneg_left (by linarith) ht.le
  have key : 2 * a ≤ t * q * ((N : ℝ) * c) + t * (2 * (((N : ℝ) - m) * c)) := by
    have e : t * (q * r + 2 * u) = t * q * r + t * (2 * u) := by ring
    linarith
  have hx : m / (N : ℝ) * (N : ℝ) = m := div_mul_cancel₀ m hNr.ne'
  have hx2 : t * c * (m / (N : ℝ) * (N : ℝ)) = t * c * m := by rw [hx]
  rw [div_le_iff₀ hNr]
  nlinarith [key, hx2]

end Parisi.NearFull.Proofs
