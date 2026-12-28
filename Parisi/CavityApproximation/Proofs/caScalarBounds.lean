module
public import Parisi.CavityApproximation.Statements.FiniteDerivative

namespace Parisi.CavityApproximation.Proofs

private lemma scalar_denom_pos (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < a * Real.exp h + b * Real.exp (-h) :=
  add_pos (mul_pos ha (Real.exp_pos h)) (mul_pos hb (Real.exp_pos (-h)))

private lemma scalar_slope_abs_le (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    |Parisi.caSlope a b h| ≤ 1 := by
  have hp := scalar_denom_pos a b h ha hb
  have h1 : 0 < a * Real.exp h := mul_pos ha (Real.exp_pos h)
  have h2 : 0 < b * Real.exp (-h) := mul_pos hb (Real.exp_pos (-h))
  unfold Parisi.caSlope
  rw [abs_div, abs_of_pos hp, div_le_one₀ hp, abs_le]
  constructor <;> linarith

private lemma scalar_slope_sq_le_one (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Parisi.caSlope a b h ^ 2 ≤ 1 := by
  have hs := scalar_slope_abs_le a b h ha hb
  have h0 := abs_nonneg (Parisi.caSlope a b h)
  nlinarith [sq_abs (Parisi.caSlope a b h)]

public theorem caScalarBounds : Parisi.caScalarBoundsStatement := by
  unfold Parisi.caScalarBoundsStatement
  intro a b ha hb h
  have hs := scalar_slope_abs_le a b h ha hb
  have hq := scalar_slope_sq_le_one a b h ha hb
  refine ⟨hs, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Parisi.caSlope a b h)]

end Parisi.CavityApproximation.Proofs
