module
public import Parisi.Scales.Statements.Rounding

namespace Parisi.Scales.Proofs

private theorem natCeil_cast_le_add_one (x : ℝ) (hx : 0 ≤ x) :
    ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
  have h := Nat.ceil_lt_add_one hx
  linarith

public theorem scalesCeiling : Parisi.scalesCeilingStatement := by
  intro n x y hx hy
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc : ((⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := natCeil_cast_le_add_one x hx0
  have h1 : (n : ℝ) * ((⌈x⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) * (x + 1) :=
    mul_le_mul_of_nonneg_left hc hn
  have h2 : (n : ℝ) ≤ (n : ℝ) * x := by
    have : (n : ℝ) * 1 ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_left (by linarith) hn
    linarith
  have h3 : x * (2 * (n : ℝ)) ≤ x * y := mul_le_mul_of_nonneg_left hy hx0
  have h4 : x * (2 * (n : ℝ)) = 2 * ((n : ℝ) * x) := by ring
  have h5 : (n : ℝ) * (x + 1) = (n : ℝ) * x + (n : ℝ) := by ring
  linarith

end Parisi.Scales.Proofs
