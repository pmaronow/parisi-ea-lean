module
public import Parisi.ShiftedFields.Statements.Scalar

namespace Parisi.ShiftedFields.Proofs

open MeasureTheory ProbabilityTheory

private theorem sfCoeff_mul (γ u : ℝ) (hγ : 0 < γ) (hγu : 0 < γ + u) :
    (1 / γ - 1 / (γ + u)) * (γ + u) = u / γ := by
  field_simp
  ring

private theorem sfQuadratic_integrable (γ u : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hsq : Integrable (fun x : ℝ => x ^ 2) P) :
    Integrable (Parisi.sfQuadratic γ u) P := by
  unfold Parisi.sfQuadratic
  exact (((hsq.const_mul (1 / γ - 1 / (γ + u))).sub (integrable_const _)).div_const 2)

public theorem sfIntegrateQuad : Parisi.sfIntegrateQuadStatement := by
  intro γ u hγ hu P _ hsq hmean
  have hγu : 0 < γ + u := add_pos_of_pos_of_nonneg hγ hu
  refine ⟨sfQuadratic_integrable γ u P hsq, ?_⟩
  have hc := sfCoeff_mul γ u hγ hγu
  unfold Parisi.sfQuadratic Parisi.sfCost
  rw [integral_div, integral_sub (hsq.const_mul (1 / γ - 1 / (γ + u))) (integrable_const _),
    integral_const_mul, integral_const, hmean]
  simp only [probReal_univ, one_smul]
  rw [hc]

end Parisi.ShiftedFields.Proofs
