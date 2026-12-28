module
public import Parisi.PoissonArrival.Statements.Laplace

namespace Parisi.PoissonArrival.Proofs

open MeasureTheory

private lemma realLaplace_integrable (a : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun ν : Measure ℝ => OAI.IsingPerceptron.negExp (∫⁻ x, ENNReal.ofReal (f x) ∂ν))
      (OAI.IsingPerceptron.poissonLaw (Parisi.Cascade.intensity a)) := by
  have hm : Measurable (fun ν : Measure ℝ =>
      OAI.IsingPerceptron.negExp (∫⁻ x, ENNReal.ofReal (f x) ∂ν)) :=
    OAI.IsingPerceptron.continuous_negExp.measurable.comp
      (Measure.measurable_lintegral hf.ennreal_ofReal)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ν => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (OAI.IsingPerceptron.negExp_nonneg _)]
  exact OAI.IsingPerceptron.negExp_le_one _

public theorem RealLaplace : Parisi.PoissonArrival.RealLaplaceStatement := by
  intro a _ f hf hpos
  exact ⟨realLaplace_integrable a f hf,
    OAI.IsingPerceptron.poissonLaw_laplace (Parisi.Cascade.intensity a) hf hpos⟩

end Parisi.PoissonArrival.Proofs
