module
public import Parisi.Gaussian.Statements.Moments
import Mathlib.Tactic.Ring

namespace Parisi.Gaussian.Proofs

open MeasureTheory

private theorem mul_eq_polar_scalar (x y : ℝ) :
    x * y = ((x + y) ^ 2 - x ^ 2 - y ^ 2) / 2 := by
  ring

public theorem GaussianPolarizeIntegral : Parisi.GaussianPolarizeIntegralStatement := by
  intro Ω _ μ X Y hX hY hS
  have hfun : (fun z => X z * Y z) =
      fun z => ((X z + Y z) ^ 2 - X z ^ 2 - Y z ^ 2) / 2 :=
    funext fun z => mul_eq_polar_scalar (X z) (Y z)
  have hint : Integrable (fun z => ((X z + Y z) ^ 2 - X z ^ 2 - Y z ^ 2) / 2) μ :=
    ((hS.sub' hX).sub' hY).div_const 2
  rw [hfun]
  refine ⟨hint, ?_⟩
  rw [integral_div, integral_sub (hS.sub' hX) hY, integral_sub hS hX]

end Parisi.Gaussian.Proofs
