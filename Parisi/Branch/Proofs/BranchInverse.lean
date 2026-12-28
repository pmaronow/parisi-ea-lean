module
public import Parisi.Branch.Statements.Product

namespace Parisi.Branch.Proofs

theorem one_add_pos_of_nonneg_aux {x : ℝ} (hx : 0 ≤ x) : (0 : ℝ) < 1 + x := by
  linarith

theorem one_sub_div_eq_inv_aux {x : ℝ} (hx : 0 ≤ x) :
    1 - x / (1 + x) = (1 + x)⁻¹ := by
  have hne : (1 + x) ≠ 0 := ne_of_gt (one_add_pos_of_nonneg_aux hx)
  have h : (1 + x) * (1 + x)⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (-1 : ℝ) * h

theorem div_le_self_aux {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ x :=
  div_le_self hx (by linarith)

theorem inverse_pow_bound_aux (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (n : ℝ) * x ≤ ((1 + x) ^ n)⁻¹ := by
  have hpos : (0 : ℝ) < 1 + x := one_add_pos_of_nonneg_aux hx
  have hy0 : 0 ≤ x / (1 + x) := div_nonneg hx hpos.le
  have hy1 : x / (1 + x) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have ha2 : (-2 : ℝ) ≤ -(x / (1 + x)) := by linarith
  have hb : 1 + (n : ℝ) * (-(x / (1 + x))) ≤ (1 + -(x / (1 + x))) ^ n :=
    one_add_mul_le_pow ha2 n
  have h1a : 1 + -(x / (1 + x)) = (1 + x)⁻¹ := by
    linarith [one_sub_div_eq_inv_aux hx]
  have hpow : (1 + -(x / (1 + x))) ^ n = ((1 + x) ^ n)⁻¹ := by
    rw [h1a, inv_pow]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul : (n : ℝ) * (x / (1 + x)) ≤ (n : ℝ) * x :=
    mul_le_mul_of_nonneg_left (div_le_self_aux hx) hn
  have hna : (n : ℝ) * (-(x / (1 + x))) = -((n : ℝ) * (x / (1 + x))) := by
    ring
  rw [← hpow]
  linarith [hb, hna, hmul]

public theorem BranchInverse : Parisi.BranchInverseStatement := by
  unfold Parisi.BranchInverseStatement
  intro n x hx
  exact inverse_pow_bound_aux n hx

end Parisi.Branch.Proofs
