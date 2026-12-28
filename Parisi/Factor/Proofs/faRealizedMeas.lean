module
public import Parisi.Factor.Statements.Law

namespace Parisi.Factor.Proofs

open MeasureTheory ProbabilityTheory

private lemma faEnergy_measurable {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (σ : Spin V) :
    Measurable fun z : Noise V => profileEnergy p K z σ := by
  unfold profileEnergy amplitudeEnergy
  refine Finset.measurable_fun_sum Finset.univ ?_
  intro e _
  exact (measurable_const.mul (measurable_pi_apply e)).mul measurable_const

private lemma faBoltzmann_singleton {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (H : X → ℝ) (x : X) :
    (boltzmann H).toMeasure {x} = ENNReal.ofReal (Real.exp (H x) / ∑ y, Real.exp (H y)) := by
  unfold boltzmann
  rw [Measure.coe_toProbabilityMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  rfl

private lemma faRealized_singleton_measurable {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (σ : Spin V) :
    Measurable fun z : Noise V => ((profileKernel p K).realized z).toMeasure {σ} := by
  have h : (fun z : Noise V => ((profileKernel p K).realized z).toMeasure {σ}) =
      fun z => ENNReal.ofReal
        (Real.exp (profileEnergy p K z σ) /
          ∑ τ, Real.exp (profileEnergy p K z τ)) := by
    funext z
    exact faBoltzmann_singleton (profileEnergy p K z) σ
  rw [h]
  have hexp : ∀ τ : Spin V, Measurable fun z : Noise V => Real.exp (profileEnergy p K z τ) :=
    fun τ => (Continuous.measurable Real.continuous_exp).comp (faEnergy_measurable p K τ)
  refine Measurable.ennreal_ofReal ?_
  exact (hexp σ).div (Finset.measurable_fun_sum Finset.univ fun τ _ => hexp τ)

private lemma faMeasure_eq_sum_singletons {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (s : Set X) :
    μ s = ∑ x ∈ (Set.toFinite s).toFinset, μ {x} := by
  rw [sum_measure_singleton, Set.Finite.coe_toFinset]

private lemma faMeasure_apply_measurable {X Ω : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] (G : Ω → ProbabilityMeasure X)
    (hG : ∀ x : X, Measurable fun ω => (G ω).toMeasure {x}) (s : Set X) :
    Measurable fun ω => (G ω).toMeasure s := by
  have h : (fun ω => (G ω).toMeasure s) =
      fun ω => ∑ x ∈ (Set.toFinite s).toFinset, (G ω).toMeasure {x} :=
    funext fun ω => faMeasure_eq_sum_singletons (G ω).toMeasure s
  rw [h]
  exact Finset.measurable_fun_sum _ fun x _ => hG x

public theorem faRealizedMeas : Parisi.faRealizedMeasStatement := by
  intro V _ _ p K _
  have hmeas : Measurable fun z : Noise V => ((profileKernel p K).realized z).toMeasure :=
    Measure.measurable_of_measurable_coe _ fun s _ =>
      faMeasure_apply_measurable (fun z => (profileKernel p K).realized z)
        (fun x => faRealized_singleton_measurable p K x) s
  exact hmeas.subtype_mk

end Parisi.Factor.Proofs
