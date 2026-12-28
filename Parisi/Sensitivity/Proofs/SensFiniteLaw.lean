module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

open MeasureTheory

private theorem boltzmann_singleton_real (V : Type) [Fintype V] [DecidableEq V]
    (hK : Parisi.Contracts.SpinKernelStatement) (a z : Parisi.Noise V) (σ : Parisi.Spin V) :
    (Parisi.boltzmann (Parisi.amplitudeEnergy a z)).toMeasure.real {σ} =
      Real.exp (Parisi.amplitudeEnergy a z σ) / Parisi.partition (Parisi.amplitudeEnergy a z) := by
  unfold Parisi.Contracts.SpinKernelStatement at hK
  exact (hK.1 V (Parisi.amplitudeEnergy a z)).2.2.1 σ

private theorem boltzmann_integral_eq_sum (V : Type) [Fintype V] [DecidableEq V]
    (hK : Parisi.Contracts.SpinKernelStatement) (a z : Parisi.Noise V) (F : Parisi.Spin V → ℝ) :
    (∫ σ, F σ ∂(Parisi.boltzmann (Parisi.amplitudeEnergy a z)).toMeasure) =
      ∑ σ, Parisi.Local.spinWeight a z σ * F σ := by
  have hint : Integrable F (Parisi.boltzmann (Parisi.amplitudeEnergy a z)).toMeasure :=
    Integrable.of_finite
  rw [integral_fintype hint]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [boltzmann_singleton_real V hK a z σ, smul_eq_mul]
  rfl

public theorem SensFiniteLaw : Parisi.SensFiniteLawStatement := by
  unfold Parisi.SensFiniteLawStatement
  intro hK V _ _ a z F
  rw [boltzmann_integral_eq_sum V hK a z F]
  rfl

end Parisi.Sensitivity.Proofs
