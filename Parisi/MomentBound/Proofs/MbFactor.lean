module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private lemma mbFactor_core (m : ℕ) (hm : 4 ≤ m) (A δ c X : ℝ)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (h : δ ≤ 2 * c)
    (hX : X ≤ 8^m * δ * (A^(2*m-2) + δ^(2*m-2))) :
    X ≤ 32^m * (A^(2*m-2) + c^(2*m-2)) * δ := by
  have hk : 2*m-2 ≤ 2*m := by omega
  have h2 : (2:ℝ)^(2*m-2) ≤ 4^m := by
    calc (2:ℝ)^(2*m-2) ≤ 2^(2*m) := pow_le_pow_right₀ (by norm_num) hk
      _ = 4^m := by rw [pow_mul]; norm_num
  have hd : δ^(2*m-2) ≤ 4^m * c^(2*m-2) := by
    calc δ^(2*m-2) ≤ (2*c)^(2*m-2) := pow_le_pow_left₀ hδ h _
      _ = 2^(2*m-2) * c^(2*m-2) := mul_pow 2 c _
      _ ≤ 4^m * c^(2*m-2) := mul_le_mul_of_nonneg_right h2 (pow_nonneg hc _)
  have h1 : (1:ℝ) ≤ 4^m := one_le_pow₀ (by norm_num)
  have hA' : A^(2*m-2) ≤ 4^m * A^(2*m-2) :=
    le_mul_of_one_le_left (pow_nonneg hA _) h1
  have hS : A^(2*m-2) + δ^(2*m-2) ≤ 4^m * (A^(2*m-2) + c^(2*m-2)) := by
    rw [mul_add]
    linarith
  have h32 : (32:ℝ)^m = 8^m * 4^m := by
    rw [← mul_pow]; norm_num
  have hpos : 0 ≤ 8^m * δ := by positivity
  calc X ≤ 8^m * δ * (A^(2*m-2) + δ^(2*m-2)) := hX
    _ ≤ 8^m * δ * (4^m * (A^(2*m-2) + c^(2*m-2))) :=
        mul_le_mul_of_nonneg_left hS hpos
    _ = 32^m * (A^(2*m-2) + c^(2*m-2)) * δ := by rw [h32]; ring

public theorem MbFactor : Parisi.MbFactorStatement := by
  intro d m hm a b h hH
  have hc : (0:ℝ) ≤ 1 / (d.val:ℝ) := by positivity
  have h' : |a - b| ≤ 2 * (1 / (d.val:ℝ)) := by
    rw [div_eq_mul_one_div] at h
    exact h
  exact mbFactor_core m hm |a| |a - b| (1 / (d.val:ℝ)) |a^(2*m-1) - b^(2*m-1)|
    (abs_nonneg a) (abs_nonneg _) hc h' hH

end Parisi.MomentBound.Proofs
