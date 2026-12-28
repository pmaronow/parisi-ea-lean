module
public import Parisi.Profile.Statements.Columns

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private theorem scaleField_variance_eq (γ : ℝ) (hγ : 0 < γ) :
    NNReal.mk (Real.sqrt γ ^ 2) (sq_nonneg _) * 1 = γ.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.coe_toNNReal _ hγ.le]
  exact Real.sq_sqrt hγ.le

public theorem profileScaleField : Parisi.profileScaleFieldStatement := by
  unfold Parisi.profileScaleFieldStatement
  intro p
  have hγ : 0 < p.γ := p.hγ
  refine ⟨measurable_const_mul _, ?_⟩
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt p.γ)
  rw [mul_zero, scaleField_variance_eq p.γ hγ] at hmap
  exact hmap

end Parisi.Profile.Proofs
