module
public import Parisi.RetentionIdentity.Statements.Bounds

namespace Parisi.RetentionIdentity.Proofs

public theorem riIncrementPoint : Parisi.riIncrementPointStatement := by
  intro c t R q u hc ht hq hqR hcu huc
  have hR : 0 ≤ R := le_trans hq hqR
  have hcR : 0 ≤ c * R := mul_nonneg hc hR
  have htR : 0 ≤ t * R := mul_nonneg ht.le hR
  have hd0 : 0 ≤ t / 4 * (R - q) :=
    mul_nonneg (by linarith) (by linarith)
  have hd1 : t / 4 * (R - q) ≤ t / 4 * R := by
    have h4 : 0 ≤ t / 4 * q := mul_nonneg (by linarith) hq
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith [hcR, htR, hd1, hcu, hc, ht, hR]
  · nlinarith [hcR, htR, hd0, huc, hc, ht, hR]

end Parisi.RetentionIdentity.Proofs
