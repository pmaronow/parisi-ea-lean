module
public import Parisi.PoissonWeights.Statements.Slots

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory

private lemma slot_partial_sum_measurable (f : ℝ → ℝ) (hf : Measurable f) (k : ℕ) :
    Measurable (fun x : ℕ → ℝ => ∑ j ∈ Finset.range k, ENNReal.ofReal (f (x j))) := by
  refine Finset.measurable_fun_sum _ (fun j _ => ?_)
  exact (hf.comp (measurable_pi_apply j)).ennreal_ofReal

private lemma cell_sum_measurable (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun p : ℕ × (ℕ → ℝ) => ∑ j ∈ Finset.range p.1, ENNReal.ofReal (f (p.2 j))) := by
  refine measurable_from_prod_countable_right (fun k => ?_)
  exact slot_partial_sum_measurable f hf k

public theorem BadCountMeasurable : Parisi.PoissonWeights.BadCountMeasurableStatement := by
  unfold Parisi.PoissonWeights.BadCountMeasurableStatement
  intro hf
  have hcell : Measurable (fun p : ℕ × (ℕ → ℝ) =>
      ∑ j ∈ Finset.range p.1, ENNReal.ofReal (Parisi.PoissonWeights.badCost (p.2 j))) :=
    cell_sum_measurable Parisi.PoissonWeights.badCost hf
  have hterm : ∀ n : ℕ, Measurable (fun e : ℕ → ℕ × (ℕ → ℝ) =>
      ∑ j ∈ Finset.range (e n).1, ENNReal.ofReal (Parisi.PoissonWeights.badCost ((e n).2 j))) :=
    fun n => hcell.comp (measurable_pi_apply n)
  exact Measurable.tsum (f := fun (n : ℕ) (e : ℕ → ℕ × (ℕ → ℝ)) =>
      ∑ j ∈ Finset.range (e n).1, ENNReal.ofReal (Parisi.PoissonWeights.badCost ((e n).2 j)))
    hterm

end Parisi.PoissonWeights.Proofs
