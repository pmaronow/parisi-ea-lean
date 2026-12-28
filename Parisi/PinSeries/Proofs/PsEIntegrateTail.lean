module
public import Parisi.PinSeries.Statements.Expansion

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private theorem tailFactor_nonneg (C q : ℝ) (k : ℕ) (hC : 1 ≤ C) (hq : 1 ≤ q) :
    0 ≤ Real.rpow (C * q) q * Real.rpow (1 + (k : ℝ)) (-q) := by
  have hCq : 0 ≤ C * q := by nlinarith
  have hk : 0 ≤ 1 + (k : ℝ) := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact mul_nonneg (Real.rpow_nonneg hCq q) (Real.rpow_nonneg hk (-q))

public theorem PsEIntegrateTail : Parisi.PsEIntegrateTailStatement := by
  unfold Parisi.PsEIntegrateTailStatement
  intro X _ μ C q b n k w u v hC hq hu hv hpt hbound
  have hR := tailFactor_nonneg C q k hC hq
  have hmajor : Integrable
      (fun ω => (Real.rpow (C * q) q * Real.rpow (1 + (k : ℝ)) (-q)) * v ω) μ :=
    hv.const_mul _
  have h1 : (∫ ω, u ω ∂μ) ≤
      ∫ ω, (Real.rpow (C * q) q * Real.rpow (1 + (k : ℝ)) (-q)) * v ω ∂μ :=
    integral_mono hu hmajor (fun ω => hpt ω)
  rw [integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hbound hR
  have key : (Real.rpow (C * q) q * Real.rpow (1 + (k : ℝ)) (-q)) *
      (Parisi.Spatial.pinCost C b n q * w) = Parisi.Spatial.tailCost C b n k q * w := by
    unfold Parisi.Spatial.tailCost
    ring
  exact h1.trans (h2.trans (le_of_eq key))

end Parisi.PinSeries.Proofs
