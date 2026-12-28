module
public import Parisi.Sensitivity.Statements.Basic

namespace Parisi.Sensitivity.Proofs

private theorem amplitudeEnergy_continuous {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (τ : Parisi.Spin V) :
    Continuous (fun z : Parisi.Noise V => Parisi.amplitudeEnergy a z τ) := by
  unfold Parisi.amplitudeEnergy
  exact continuous_finsetSum _ (fun e _ =>
    (continuous_const.mul (continuous_apply e)).mul continuous_const)

private theorem partition_continuous {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) :
    Continuous (fun z : Parisi.Noise V => Parisi.partition (Parisi.amplitudeEnergy a z)) := by
  unfold Parisi.partition
  exact continuous_finsetSum _ (fun τ _ =>
    Real.continuous_exp.comp (amplitudeEnergy_continuous a τ))

private theorem partition_pos {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) :
    0 < Parisi.partition (Parisi.amplitudeEnergy a z) := by
  unfold Parisi.partition
  exact Finset.sum_pos (fun τ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩

private theorem spinWeight_continuous {V : Type} [Fintype V] [DecidableEq V]
    (a : Parisi.Noise V) (σ : Parisi.Spin V) :
    Continuous (fun z : Parisi.Noise V => Parisi.Local.spinWeight a z σ) := by
  unfold Parisi.Local.spinWeight
  exact (Real.continuous_exp.comp (amplitudeEnergy_continuous a σ)).div
    (partition_continuous a) (fun z => (partition_pos a z).ne')

private theorem spinWeight_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) (σ : Parisi.Spin V) :
    0 ≤ Parisi.Local.spinWeight a z σ := by
  unfold Parisi.Local.spinWeight
  exact div_nonneg (Real.exp_pos _).le (partition_pos a z).le

private theorem spinWeight_sum {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) :
    ∑ σ, Parisi.Local.spinWeight a z σ = 1 := by
  unfold Parisi.Local.spinWeight
  rw [← Finset.sum_div]
  exact div_self (partition_pos a z).ne'

private theorem sensThermal_bound {V : Type} [Fintype V] [DecidableEq V]
    (a z : Parisi.Noise V) (F : Parisi.Spin V → ℝ) (M : ℝ)
    (hF : ∀ σ, |F σ| ≤ M) : |Parisi.sensThermal a z F| ≤ M := by
  unfold Parisi.sensThermal
  calc |∑ σ, Parisi.Local.spinWeight a z σ * F σ|
      ≤ ∑ σ, |Parisi.Local.spinWeight a z σ * F σ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ, Parisi.Local.spinWeight a z σ * |F σ| := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [abs_mul, abs_of_nonneg (spinWeight_nonneg a z σ)]
    _ ≤ ∑ σ, Parisi.Local.spinWeight a z σ * M :=
        Finset.sum_le_sum (fun σ _ =>
          mul_le_mul_of_nonneg_left (hF σ) (spinWeight_nonneg a z σ))
    _ = M := by rw [← Finset.sum_mul, spinWeight_sum, one_mul]

private theorem sensWeights_proof : Parisi.SensWeightsStatement := by
  unfold Parisi.SensWeightsStatement
  intro V _ _ a
  exact ⟨fun σ => spinWeight_continuous a σ,
    fun z => ⟨fun σ => spinWeight_nonneg a z σ, spinWeight_sum a z,
      fun F M hF => sensThermal_bound a z F M hF⟩⟩

public theorem SensWeights : Parisi.SensWeightsStatement := by
  exact sensWeights_proof

end Parisi.Sensitivity.Proofs
