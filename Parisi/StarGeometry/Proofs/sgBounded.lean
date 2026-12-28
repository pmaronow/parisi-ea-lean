module
public import Parisi.StarGeometry.Statements.Sampling

namespace Parisi.StarGeometry.Proofs

open MeasureTheory

private theorem sgBounded_integrable_of_prob {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (F : Y → ℝ) (M : ℝ)
    (hF : Measurable F) (hM : ∀ σ, |F σ| ≤ M) : Integrable F ν :=
  Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun σ : Y => by
      rw [Real.norm_eq_abs]
      exact hM σ)

private theorem sgBounded_abs_integral_le_of_prob {Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (F : Y → ℝ) (M : ℝ)
    (hM : ∀ σ, |F σ| ≤ M) : |∫ σ, F σ ∂ν| ≤ M := by
  have h : ‖∫ σ, F σ ∂ν‖ ≤ M * ν.real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun σ : Y => by
        rw [Real.norm_eq_abs]
        exact hM σ)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

public theorem sgBounded : Parisi.sgBoundedStatement := by
  unfold Parisi.sgBoundedStatement
  intro X Y _ _ μ _ G F M hF hM hmeas
  refine ⟨fun x => sgBounded_integrable_of_prob (G x).toMeasure F M hF hM, ?_⟩
  refine Integrable.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x : X => ?_)
  rw [Real.norm_eq_abs]
  exact sgBounded_abs_integral_le_of_prob (G x).toMeasure F M hM

end Parisi.StarGeometry.Proofs
