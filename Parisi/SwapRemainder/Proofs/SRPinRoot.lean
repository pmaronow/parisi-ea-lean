module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

private theorem srPinRoot_mean_le {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (w : ℝ)
    (ha : ∀ x, a x ≤ w) : Parisi.mean a ≤ w := by
  have hcard : (0:ℝ) < (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold Parisi.mean
  rw [div_le_iff₀ hcard]
  calc ∑ x, a x ≤ ∑ _x : X, w := Finset.sum_le_sum fun x _ => ha x
    _ = w * (Fintype.card X : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private theorem srPinRoot_exp_le (m : ℕ) (hm : 4 ≤ m) : (1:ℝ) / (m:ℝ)^2 ≤ (1:ℝ) / 2 := by
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : (0:ℝ) < (m:ℝ)^2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  nlinarith

private theorem srPinRoot_sqrt_le_rpow (m : ℕ) (w : ℝ) (hm : 4 ≤ m) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : Real.sqrt w ≤ Real.rpow w ((1:ℝ) / (m:ℝ)^2) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge' hw0 hw1 (by positivity) (srPinRoot_exp_le m hm)

public theorem SRPinRoot : Parisi.SRPinRootStatement := by
  unfold Parisi.SRPinRootStatement
  intro X _ _ a m w hm hw0 hw1 ha
  exact (Real.sqrt_le_sqrt (srPinRoot_mean_le a w ha)).trans
    (srPinRoot_sqrt_le_rpow m w hm hw0 hw1)

end Parisi.SwapRemainder.Proofs
