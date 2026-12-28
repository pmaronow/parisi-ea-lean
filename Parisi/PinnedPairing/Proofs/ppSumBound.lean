module
public import Parisi.PinnedPairing.Statements.Summation

namespace Parisi.PinnedPairing.Proofs

private theorem bin_nonneg_ppSum (n k : ℕ) : 0 ≤ Parisi.Spatial.bin n k := by
  unfold Parisi.Spatial.bin
  exact Nat.cast_nonneg _

private theorem norm_term_le_ppSum (n : ℕ) (a P : ℕ → ℝ) (K : ℝ) (hA : ∀ k, |a k| ≤ K * P k)
    (k : ℕ) : ‖Parisi.Spatial.bin n k * a k‖ ≤ K * (Parisi.Spatial.bin n k * P k) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bin_nonneg_ppSum n k)]

  calc Parisi.Spatial.bin n k * |a k|
      ≤ Parisi.Spatial.bin n k * (K * P k) :=
        mul_le_mul_of_nonneg_left (hA k) (bin_nonneg_ppSum n k)
    _ = K * (Parisi.Spatial.bin n k * P k) := by ring

public theorem ppSumBound : Parisi.ppSumBoundStatement := by
  intro n a P s K D hK hs hP hD hA

  have hmaj : HasSum (fun k => K * (Parisi.Spatial.bin n k * P k))
      (K * ∑' k, Parisi.Spatial.bin n k * P k) :=
    hP.hasSum.mul_left K

  have hnorm : ‖s‖ ≤ K * ∑' k, Parisi.Spatial.bin n k * P k :=
    HasSum.norm_le_of_bounded hs hmaj (norm_term_le_ppSum n a P K hA)
  rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hD hK)

end Parisi.PinnedPairing.Proofs
