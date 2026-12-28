module
public import Parisi.Profile.Statements.Bounds

namespace Parisi.Profile.Proofs

open MeasureTheory

private lemma norm_fiber_eq {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure B) (f : A × B → ℝ)
    (hpos : ∀ x, 0 < f x) : ∀ a, ∫ b, ‖f (a, b)‖ ∂ρ = ∫ b, f (a, b) ∂ρ := by
  intro a
  congr 1
  funext b
  exact Real.norm_of_nonneg (hpos (a, b)).le

public theorem profileConstantFibers : Parisi.profileConstantFibersStatement := by
  intro A B _ _ μ ρ _ _ F h m hmeas hfib
  have hF : Measurable (F h) := Measurable.of_uncurry_left (f := F) hmeas
  have hpos : ∀ x : A × B, 0 < F h x := fun x => (hfib x.1).1 x.2
  have hint : ∀ a, ∫ b, F h (a, b) ∂ρ = m := fun a => (hfib a).2.2
  have hnorm : ∀ a, ∫ b, ‖F h (a, b)‖ ∂ρ = m := by
    intro a
    rw [norm_fiber_eq ρ (F h) hpos a]
    exact hint a
  have hconst : (fun a => ∫ b, ‖F h (a, b)‖ ∂ρ) = fun _ => m := funext hnorm
  have hprod : Integrable (F h) (μ.prod ρ) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun a => (hfib a).2.1), ?_⟩
    rw [hconst]
    exact integrable_const m
  refine ⟨hpos, hprod, ?_⟩
  rw [integral_prod (F h) hprod]
  simp only [hint]
  simp

end Parisi.Profile.Proofs
