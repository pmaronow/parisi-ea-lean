module
public import Parisi.WeightedInterpolation.Statements.Comparison

namespace Parisi.WeightedInterpolation.Proofs

open MeasureTheory

private lemma scale_sqrt_mul (x a : ℝ) (hx : 0 < Real.sqrt x) :
    Parisi.WeightedInterpolation.scale x * (Real.sqrt x * a) = a / 2 := by
  unfold Parisi.WeightedInterpolation.scale
  have hne : Real.sqrt x ≠ 0 := ne_of_gt hx
  field_simp

public theorem RateReduction : Parisi.WeightedInterpolation.RateReductionStatement := by
  intro Ω _ μ f g hf hg u hu a b ha hb
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
  have hs' : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (sub_pos.mpr hu.2)
  rw [integral_sub (hf.const_mul (Parisi.WeightedInterpolation.scale u))
      (hg.const_mul (Parisi.WeightedInterpolation.scale (1 - u))),
    integral_const_mul, integral_const_mul, ha, hb,
    scale_sqrt_mul u a hs, scale_sqrt_mul (1 - u) b hs']
  ring

end Parisi.WeightedInterpolation.Proofs
