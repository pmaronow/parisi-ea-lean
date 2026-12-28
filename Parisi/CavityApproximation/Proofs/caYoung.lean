module
public import Parisi.CavityApproximation.Statements.Rate

namespace Parisi.CavityApproximation.Proofs

private lemma caYoung_square_bound (d a b : ℝ) :
    d * (a + b) ≤ d * d + (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (d - a), sq_nonneg (d - b)]

private lemma caYoung_pointwise (n x y : ℝ) (hn : 0 ≤ n)
    (h : |Real.log x - Real.log y| ≤ |x - y| * (x⁻¹ + y⁻¹)) :
    Real.sqrt n * |Real.log x - Real.log y| ≤
      n * (x - y) ^ 2 + ((x⁻¹) ^ 2 + (y⁻¹) ^ 2) / 2 := by
  have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn
  have habs : |x - y| * |x - y| = (x - y) * (x - y) := abs_mul_abs_self (x - y)
  have hd2 : (Real.sqrt n * |x - y|) * (Real.sqrt n * |x - y|) = n * (x - y) ^ 2 := by
    linear_combination (|x - y| * |x - y|) * hss + n * habs
  have hmul : Real.sqrt n * |Real.log x - Real.log y|
      ≤ Real.sqrt n * (|x - y| * (x⁻¹ + y⁻¹)) :=
    mul_le_mul_of_nonneg_left h hs0
  have hrew : Real.sqrt n * (|x - y| * (x⁻¹ + y⁻¹))
      = (Real.sqrt n * |x - y|) * (x⁻¹ + y⁻¹) := by ring
  have hcore := caYoung_square_bound (Real.sqrt n * |x - y|) (x⁻¹) (y⁻¹)
  rw [hd2] at hcore
  calc Real.sqrt n * |Real.log x - Real.log y|
      ≤ Real.sqrt n * (|x - y| * (x⁻¹ + y⁻¹)) := hmul
    _ = (Real.sqrt n * |x - y|) * (x⁻¹ + y⁻¹) := hrew
    _ ≤ n * (x - y) ^ 2 + ((x⁻¹) ^ 2 + (y⁻¹) ^ 2) / 2 := by
      have hd : (Real.sqrt n * |x - y|) * (x⁻¹ + y⁻¹)
          ≤ n * (x - y) ^ 2 + ((x⁻¹) ^ 2 + (y⁻¹) ^ 2) / 2 := by
        have := hcore
        linarith [this]
      exact hd

public theorem caYoung : Parisi.caYoungStatement := by
  unfold Parisi.caYoungStatement
  intro hlog n hn x y hx hy
  unfold Parisi.caLogDistStatement at hlog
  exact caYoung_pointwise n x y hn (hlog x y hx hy)

end Parisi.CavityApproximation.Proofs
