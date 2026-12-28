module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open MeasureTheory Parisi Parisi.Local

private theorem sens_cavity_energy_measurable
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (τ : Spin (Outside i)) :
    Measurable (fun a : Noise (Outside i) =>
      profileEnergy p (cavityProfile K i) a τ) := by
  simp only [profileEnergy, amplitudeEnergy]
  exact Finset.measurable_sum _ fun e _ =>
    ((measurable_const.mul (measurable_pi_apply e)).mul_const _)

private theorem sens_cavity_energy_pair_measurable
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (τ : Spin (Outside i)) :
    Measurable (fun y : Noise (Outside i) × (Outside i → ℝ) =>
      profileEnergy p (cavityProfile K i) y.1 τ) := by
  simp only [profileEnergy, amplitudeEnergy]
  exact Finset.measurable_sum _ fun e _ =>
    ((measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).mul_const _)

private theorem sens_incident_pair_measurable
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (τ : Spin (Outside i)) :
    Measurable (fun y : Noise (Outside i) × (Outside i → ℝ) =>
      incident p K i y.2 τ) := by
  unfold incident
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_const.mul ((measurable_pi_apply j).comp measurable_snd)).mul_const _)

private theorem sens_cavity_partition_measurable
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) :
    Measurable (fun a : Noise (Outside i) =>
      partition (profileEnergy p (cavityProfile K i) a)) := by
  unfold partition
  exact Finset.measurable_sum _ fun τ _ =>
    Real.measurable_exp.comp (sens_cavity_energy_measurable p V K i τ)

private theorem sens_cavity_partition_pair_measurable
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) :
    Measurable (fun y : Noise (Outside i) × (Outside i → ℝ) =>
      partition (profileEnergy p (cavityProfile K i) y.1)) := by
  exact (sens_cavity_partition_measurable p V K i).comp measurable_fst

private theorem sens_cavity_numerator_pair_measurable
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (h : ℝ) :
    Measurable (fun y : Noise (Outside i) × (Outside i → ℝ) =>
      ∑ τ : Spin (Outside i),
        Real.exp (profileEnergy p (cavityProfile K i) y.1 τ) *
          (2 * Real.cosh (h + incident p K i y.2 τ))) := by
  apply Finset.measurable_sum
  intro τ hτ
  have hE := sens_cavity_energy_pair_measurable p V K i τ
  have hI := sens_incident_pair_measurable p V K i τ
  have hC : Measurable (fun y : Noise (Outside i) × (Outside i → ℝ) =>
      Real.cosh (h + incident p K i y.2 τ)) :=
    Real.continuous_cosh.measurable.comp (measurable_const.add hI)
  exact (Real.measurable_exp.comp hE).mul (measurable_const.mul hC)

private theorem sens_boltzmann_integral_eq_sum
    (hFinite : SensFiniteLawStatement) (hKernel : Contracts.SpinKernelStatement)
    (V : Type) [Fintype V] [DecidableEq V] (a z : Noise V)
    (F : Spin V → ℝ) :
    (∫ σ, F σ ∂(boltzmann (amplitudeEnergy a z)).toMeasure) =
      (∑ σ, Real.exp (amplitudeEnergy a z σ) * F σ) /
        partition (amplitudeEnergy a z) := by
  have hEval := hFinite hKernel V a z F
  have hSum :
      sensThermal a z F =
        (∑ σ, Real.exp (amplitudeEnergy a z σ) * F σ) /
          partition (amplitudeEnergy a z) := by
    unfold sensThermal Local.spinWeight
    calc
      (∑ σ, (Real.exp (amplitudeEnergy a z σ) /
          partition (amplitudeEnergy a z)) * F σ) =
          ∑ σ, (Real.exp (amplitudeEnergy a z σ) * F σ) /
            partition (amplitudeEnergy a z) := by
              apply Finset.sum_congr rfl
              intro σ hσ
              ring
      _ = _ := by rw [Finset.sum_div]
  exact hEval.trans hSum

private theorem sens_ratio_integral_formula
    (hFinite : SensFiniteLawStatement) (hKernel : Contracts.SpinKernelStatement)
    (p : Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Profile V) (i : V) (h : ℝ)
    (y : Noise (Outside i) × (Outside i → ℝ)) :
    sensRatio p K i h y = Real.log
      ((∑ τ : Spin (Outside i),
        Real.exp (profileEnergy p (cavityProfile K i) y.1 τ) *
          (2 * Real.cosh (h + incident p K i y.2 τ))) /
        partition (profileEnergy p (cavityProfile K i) y.1)) := by
  unfold sensRatio
  rw [show
      (∫ τ, 2 * Real.cosh (h + incident p K i y.2 τ)
        ∂((deleteSite p K i).realized y.1).toMeasure) =
        (∑ τ : Spin (Outside i),
          Real.exp (profileEnergy p (cavityProfile K i) y.1 τ) *
            (2 * Real.cosh (h + incident p K i y.2 τ))) /
          partition (profileEnergy p (cavityProfile K i) y.1) by
    simpa [deleteSite, SpinKernel.realized, profileKernel, profileEnergy] using
      (sens_boltzmann_integral_eq_sum hFinite hKernel (Outside i)
        (amplitudes p (cavityProfile K i)) y.1
        (fun τ => 2 * Real.cosh (h + incident p K i y.2 τ)))]

public theorem SensRatioMeas : Parisi.SensRatioMeasStatement := by
  unfold Parisi.SensRatioMeasStatement
  intro hFinite hKernel p V hV hDec K i h
  constructor
  · let N : Noise (Outside i) × (Outside i → ℝ) → ℝ := fun y =>
      ∑ τ : Spin (Outside i),
        Real.exp (profileEnergy p (cavityProfile K i) y.1 τ) *
          (2 * Real.cosh (h + incident p K i y.2 τ))
    let D : Noise (Outside i) × (Outside i → ℝ) → ℝ := fun y =>
      partition (profileEnergy p (cavityProfile K i) y.1)
    have hN : Measurable N := by
      exact sens_cavity_numerator_pair_measurable p V K i h
    have hD : Measurable D := by
      exact sens_cavity_partition_pair_measurable p V K i
    have hQ : Measurable (fun y => N y / D y) := Measurable.div hN hD
    have hLog : Measurable (fun y => Real.log (N y / D y)) :=
      Real.measurable_log.comp hQ
    have hEq :
        (fun y => sensRatio p K i h y) =
          (fun y => Real.log (N y / D y)) := by
      funext y
      exact sens_ratio_integral_formula hFinite hKernel p V K i h y
    change Measurable (fun y => sensRatio p K i h y)
    rw [hEq]
    exact hLog
  · unfold sensDeletedLog
    exact Real.measurable_log.comp (sens_cavity_partition_measurable p V K i)

end Parisi.Sensitivity.Proofs
