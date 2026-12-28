module
public import Parisi.Regression.Statements.Residual

namespace Parisi.Regression.Proofs

private lemma regScalar_sq_sum (γ v : ℝ) (hpos : 0 < γ + v) :
    γ * v / (γ + v) + v ^ 2 / (γ + v) = v := by
  rw [← add_div, div_eq_iff hpos.ne']
  ring

private lemma regScalar_slope_le (γ v : ℝ) (hγ : 0 < γ) (hv : 0 ≤ v) :
    v ^ 2 / (γ + v) ≤ v ^ 2 / γ :=
  div_le_div_of_nonneg_left (sq_nonneg v) hγ (by linarith)

private lemma regScalar_ratio (γ v : ℝ) (hpos : 0 < γ + v) :
    v / (γ + v) * Real.sqrt (γ + v) = v / Real.sqrt (γ + v) := by
  have hs : 0 < Real.sqrt (γ + v) := Real.sqrt_pos.2 hpos
  have hss : Real.sqrt (γ + v) ^ 2 = γ + v := Real.sq_sqrt hpos.le
  rw [div_mul_eq_mul_div, div_eq_div_iff hpos.ne' hs.ne']
  linear_combination v * hss

public theorem RegScalarVariance : Parisi.RegScalarVarianceStatement := by
  intro γ v hγ hv
  have hpos : 0 < γ + v := by linarith
  have hnn : 0 ≤ γ * v / (γ + v) := div_nonneg (mul_nonneg hγ.le hv) hpos.le
  have hd : Real.sqrt (γ * v / (γ + v)) ^ 2 = γ * v / (γ + v) := Real.sq_sqrt hnn
  have hl : (v / Real.sqrt (γ + v)) ^ 2 = v ^ 2 / (γ + v) := by
    rw [div_pow, Real.sq_sqrt hpos.le]
  refine ⟨?_, ?_, ?_⟩
  · show Real.sqrt (γ * v / (γ + v)) ^ 2 + (v / Real.sqrt (γ + v)) ^ 2 = v
    rw [hd, hl]
    exact regScalar_sq_sum γ v hpos
  · show (v / Real.sqrt (γ + v)) ^ 2 ≤ v ^ 2 / γ
    rw [hl]
    exact regScalar_slope_le γ v hγ hv
  · exact regScalar_ratio γ v hpos

end Parisi.Regression.Proofs
