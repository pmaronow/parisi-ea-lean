module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

private lemma rpow_sq_eq (x : ℝ) (hx : 0 ≤ x) (a : ℝ) :
    (Real.rpow x a) ^ 2 = Real.rpow x (a * 2) := by
  have h1 : Real.rpow x (a * 2) = (Real.rpow x a) ^ (2:ℝ) := Real.rpow_mul hx a 2
  rw [h1]
  exact (Real.rpow_two _).symm

private lemma exp_sq_eq (H : ℝ) (m : ℕ) :
    Real.exp (H * (m:ℝ)^5) ^ 2 = Real.exp (2 * H * (m:ℝ)^5) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

public theorem ppMomentSquare : Parisi.ppMomentSquareStatement := by
  intro d m H h hh hle
  have hx : (0:ℝ) ≤ (d.val : ℝ) := Nat.cast_nonneg _
  have hE : Real.exp (H * (m:ℝ)^5) ^ 2 = Real.exp (2 * H * (m:ℝ)^5) :=
    exp_sq_eq H m
  have hD : (Real.rpow d.val (-(m:ℝ)/2)) ^ 2 = Parisi.ppFloor d m := by
    unfold Parisi.ppFloor
    rw [rpow_sq_eq _ hx]
    congr 1
    ring
  have hsq := pow_le_pow_left₀ hh hle 2
  calc h ^ 2
      ≤ (Real.exp (H * (m:ℝ)^5) * Real.rpow d.val (-(m:ℝ)/2)) ^ 2 := hsq
    _ = Real.exp (H * (m:ℝ)^5) ^ 2 * (Real.rpow d.val (-(m:ℝ)/2)) ^ 2 := mul_pow _ _ _
    _ = Real.exp (2 * H * (m:ℝ)^5) * Parisi.ppFloor d m := by rw [hE, hD]

end Parisi.PinnedPairing.Proofs
