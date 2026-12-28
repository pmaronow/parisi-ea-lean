module
public import Parisi.Chaining.Statements.Bounds

namespace Parisi.Chaining.Proofs

open MeasureTheory

private lemma norm_ciSup_le_sum_norms {Ω I : Type} [Fintype I] [Nonempty I]
    (X : I → Ω → ℝ) (x : Ω) :
    ‖⨆ i, X i x‖ ≤ ∑ i, ‖X i x‖ := by
  obtain ⟨i, hi⟩ : ∃ i, X i x = ⨆ j, X j x := exists_eq_ciSup_of_finite
  rw [← hi]
  exact Finset.single_le_sum (f := fun j => ‖X j x‖) (fun j _ => norm_nonneg (X j x))
    (Finset.mem_univ i)

private lemma integrable_sum_norms {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (X : I → Ω → ℝ) (hXint : ∀ i, Integrable (X i) μ) :
    Integrable (fun x => ∑ i, ‖X i x‖) μ :=
  integrable_finsetSum Finset.univ (fun i _ => (hXint i).norm)

public theorem ChainingSupIntegrable : Parisi.ChainingSupIntegrableStatement := by
  intro Ω I _ _ _ P X hX hXint
  have hsup : Measurable (fun x => ⨆ i, X i x) := Measurable.iSup hX
  refine ⟨hsup, ?_⟩
  exact Integrable.mono' (integrable_sum_norms P.toMeasure X hXint)
    hsup.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => norm_ciSup_le_sum_norms X x)

end Parisi.Chaining.Proofs
