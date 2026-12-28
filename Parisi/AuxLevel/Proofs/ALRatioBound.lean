module
public import Parisi.AuxLevel.Statements.Regularity

namespace Parisi.AuxLevel.Proofs

private lemma ratio_le_one_of_le {x Z : ℝ} (hZ : 0 < Z) (h : |x| ≤ Z) :
    |x / Z| ≤ 1 := by
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ, one_mul]
  exact h

private lemma ratio_bound_of_le {x Z c : ℝ} (hZ : 0 < Z) (h : |x| ≤ c * Z) :
    |x / Z| ≤ c := by
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact h

private lemma triangle_sub_le (p q : ℝ) : |p - q| ≤ |p| + |q| := by
  have h := abs_add_le p (-q)
  rw [abs_neg] at h
  rw [sub_eq_add_neg]
  exact h

private lemma prod_abs_le_one {a r s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    |a * r * s| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_of_pos ha]
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hs0 : 0 ≤ |s| := abs_nonneg s
  have h1 : a * |r| ≤ 1 := by
    calc a * |r| ≤ a * 1 := mul_le_mul_of_nonneg_left hr ha.le
      _ = a := mul_one a
      _ ≤ 1 := ha1
  have h2 : a * |r| * |s| ≤ 1 * 1 := by
    apply mul_le_mul h1 hs (abs_nonneg s) (by norm_num)
  linarith

public theorem ALRatioBound : Parisi.ALRatioBoundStatement := by
  intro n a Z T S U ha ha1 hZ hT hS hU
  have hTZ : |T / Z| ≤ 1 := ratio_le_one_of_le hZ hT
  have hSZ : |S / Z| ≤ 1 := ratio_le_one_of_le hZ hS
  have hUZ : |U / Z| ≤ 2 * ((n : ℝ) + 1) + 1 := ratio_bound_of_le hZ hU
  have hP : |a * (T / Z) * (S / Z)| ≤ 1 := prod_abs_le_one ha ha1 hTZ hSZ
  refine ⟨hTZ, ?_⟩
  push_cast
  have htri := triangle_sub_le (U / Z) (a * (T / Z) * (S / Z))
  linarith

end Parisi.AuxLevel.Proofs
