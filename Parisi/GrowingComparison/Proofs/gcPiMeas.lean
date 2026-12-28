module
public import Parisi.GrowingComparison.Statements.Expectation

namespace Parisi.GrowingComparison.Proofs

open MeasureTheory

private lemma single_mass_measurable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) : Measurable (fun G : ProbabilityMeasure X => G.toMeasure.real {x}) := by
  have h1 : Measurable (fun G : ProbabilityMeasure X => G.toMeasure {x}) :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp measurable_subtype_coe
  exact ENNReal.measurable_toReal.comp h1

private lemma integral_pi_eq_sum {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : ProbabilityMeasure X) (f : (ι → X) → ℝ) :
    ∫ τ, f τ ∂Measure.pi (fun _ : ι => μ.toMeasure)
      = ∑ τ : ι → X, (∏ i, μ.toMeasure.real {τ i}) • f τ := by
  have : IsProbabilityMeasure μ.toMeasure := μ.prop
  have hmass : ∀ τ : ι → X,
      (Measure.pi (fun _ : ι => μ.toMeasure)).real {τ} = ∏ i, μ.toMeasure.real {τ i} := by
    intro τ
    simp only [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  rw [integral_fintype (Integrable.of_finite)]
  exact Finset.sum_congr rfl fun τ _ => by rw [hmass τ]

private lemma sum_mass_measurable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] (f : (ι → X) → ℝ) :
    Measurable (fun G : ProbabilityMeasure X =>
      ∑ τ : ι → X, (∏ i, G.toMeasure.real {τ i}) • f τ) := by
  refine Finset.measurable_sum Finset.univ fun τ _ => ?_
  have hprod : Measurable (fun G : ProbabilityMeasure X =>
      ∏ i, G.toMeasure.real {τ i}) :=
    Finset.measurable_prod Finset.univ fun i _ => single_mass_measurable (τ i)
  exact Measurable.smul_const hprod (f τ)

public theorem gcPiMeas : Parisi.gcPiMeasStatement := by
  intro d L f
  have hcongr :
      (fun G : Law (Parisi.Spin (Parisi.Torus d L)) =>
        ∫ τ, f τ ∂Measure.pi (fun _ : Parisi.gcSlots => G.toMeasure))
      = fun G => ∑ τ : Parisi.gcSlots → Parisi.Spin (Parisi.Torus d L),
          (∏ i, G.toMeasure.real {τ i}) • f τ :=
    funext fun G => integral_pi_eq_sum G f
  rw [hcongr]
  exact sum_mass_measurable f

end Parisi.GrowingComparison.Proofs
