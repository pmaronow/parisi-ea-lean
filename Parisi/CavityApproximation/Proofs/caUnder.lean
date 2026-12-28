module
public import Parisi.CavityApproximation.Statements.FiniteDerivative
public import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Parisi.CavityApproximation.Proofs

open MeasureTheory Filter Set

private theorem caUnder_aux (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F D : ℝ → X → ℝ) (hF : ∀ h, Integrable (F h) μ) (hD : ∀ h, Measurable (D h))
    (hb : ∀ h y, |D h y| ≤ 1) (hd : ∀ h y, HasDerivAt (fun x => F x y) (D h y) h) (h : ℝ) :
    Integrable (D h) μ ∧ HasDerivAt (fun x => ∫ y, F x y ∂μ) (∫ y, D h y ∂μ) h ∧
      |∫ y, D h y ∂μ| ≤ 1 := by
  have hbd : ∀ x y, ‖D x y‖ ≤ 1 := fun x y => by
    rw [Real.norm_eq_abs]; exact hb x y
  have hbd' : ∀ᵐ y ∂μ, ‖D h y‖ ≤ 1 := Filter.Eventually.of_forall fun y => hbd h y
  have hmeas : AEStronglyMeasurable (D h) μ := (hD h).aestronglyMeasurable
  have hint : Integrable (D h) μ :=
    (integrable_const (1 : ℝ)).mono' hmeas hbd'
  have hderiv : HasDerivAt (fun x => ∫ y, F x y ∂μ) (∫ y, D h y ∂μ) h := by
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := F) (F' := D) (x₀ := h) (s := univ) (bound := fun _ => (1 : ℝ))
      univ_mem
      (Filter.Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
      (hF h)
      hmeas
      (Filter.Eventually.of_forall fun y x _ => hbd x y)
      (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun y x _ => hd x y)
    exact key.2
  refine ⟨hint, hderiv, ?_⟩
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (f := D h) (C := 1) hbd'
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hnorm
  exact hnorm

public theorem caUnder : Parisi.caUnderStatement := by
  intro X _ μ _ F D hF hD hb hd h
  exact caUnder_aux X μ F D hF hD hb hd h

end Parisi.CavityApproximation.Proofs
