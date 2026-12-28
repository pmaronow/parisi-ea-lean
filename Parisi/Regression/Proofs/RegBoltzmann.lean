module
public import Parisi.Regression.Statements.Sampling

namespace Parisi.Regression.Proofs

open MeasureTheory
open scoped ENNReal

private theorem measurable_indicator_apply {X : Type} [Fintype X] [MeasurableSpace X]
    (s : Set X) (x : X) :
    Measurable fun H : X → ℝ =>
      s.indicator (fun y => ENNReal.ofReal (Real.exp (H y) / ∑ z, Real.exp (H z))) x := by
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_pi_apply x)).div
        (Finset.measurable_sum _ fun z _ =>
          Real.continuous_exp.measurable.comp (measurable_pi_apply z)))
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

private theorem boltzmann_coe_apply {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (H : X → ℝ) (s : Set X) :
    ((Parisi.boltzmann H : ProbabilityMeasure X) : Measure X) s =
      ∑ x, s.indicator (fun y => ENNReal.ofReal (Real.exp (H y) / ∑ z, Real.exp (H z))) x := by
  unfold Parisi.boltzmann
  exact PMF.toMeasure_apply_fintype _ s

private theorem measurable_boltzmann {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    Measurable (Parisi.boltzmann (X := X)) := by
  have hm : Measurable fun H : X → ℝ => ((Parisi.boltzmann H : ProbabilityMeasure X) : Measure X) := by
    refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
    simp only [boltzmann_coe_apply]
    exact Finset.measurable_sum _ fun x _ => measurable_indicator_apply s x
  exact hm.subtype_mk (p := IsProbabilityMeasure) (h := fun H => (Parisi.boltzmann H).2)

private theorem boltzmann_real_singleton {X : Type} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (H : X → ℝ) (x : X) :
    ((Parisi.boltzmann H : ProbabilityMeasure X) : Measure X).real {x} =
      Real.exp (H x) / ∑ y, Real.exp (H y) := by
  have h : ((Parisi.boltzmann H : ProbabilityMeasure X) : Measure X) {x} =
      ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)) := by
    unfold Parisi.boltzmann
    exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)
  rw [Measure.real_def, h, ENNReal.toReal_ofReal]
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun y _ => (Real.exp_pos _).le)

private theorem regG_real_singleton (V : Type) [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) (σ : Parisi.Spin V) :
    (Parisi.regG a z).toMeasure.real {σ} = Parisi.Local.spinWeight a z σ :=
  boltzmann_real_singleton (Parisi.amplitudeEnergy a z) σ

private theorem regBoltzmann_proof : Parisi.RegBoltzmannStatement := by
  intro V _ _
  exact ⟨measurable_boltzmann, fun a z σ => regG_real_singleton V a z σ⟩

public theorem RegBoltzmann : Parisi.RegBoltzmannStatement := regBoltzmann_proof

end Parisi.Regression.Proofs
