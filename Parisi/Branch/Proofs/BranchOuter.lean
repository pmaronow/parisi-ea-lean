module
public import Parisi.Branch.Statements.Moment

namespace Parisi.Branch.Proofs

open MeasureTheory

private theorem outer_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β → Z) (C : ℝ) (hf : StronglyMeasurable (Function.uncurry f))
    (hb : ∀ a, Integrable (f a) ν ∧ ‖∫ g, f a g ∂ν‖ ≤ C) :
    (∀ a, Integrable (f a) ν) ∧ Integrable (fun a => ∫ g, f a g ∂ν) μ ∧
      ‖∫ a, ∫ g, f a g ∂ν ∂μ‖ ≤ C := by
  have hsm : StronglyMeasurable (fun a => ∫ g, f a g ∂ν) :=
    hf.integral_prod_right' (ν := ν)
  have hbd : ∀ a, ‖∫ g, f a g ∂ν‖ ≤ C := fun a => (hb a).2
  have hint : Integrable (fun a => ∫ g, f a g ∂ν) μ :=
    Integrable.mono' (integrable_const |C|) hsm.aestronglyMeasurable
      (ae_of_all _ fun a => (hbd a).trans (le_abs_self C))
  refine ⟨fun a => (hb a).1, hint, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hbd)
  simpa using h

public theorem BranchOuter : Parisi.BranchOuterStatement := by
  intro n x Z _ _ _ f C hf hb
  obtain ⟨h1, h2, h3⟩ := outer_bound x.μA x.μG f C hf hb
  exact ⟨⟨h1, h2⟩, h3⟩

end Parisi.Branch.Proofs
