module

public import Parisi.Concavity.Statements.Model

public section
namespace Parisi
open Local MeasureTheory

theorem ccGaussian : CcGaussianStatement := by
  intro I _
  exact Measure.infinitePi_eq_pi (fun _ : I => ProbabilityTheory.gaussianReal 0 1)

theorem ccEnergy_of_features (hf : CcFeaturesStatement) : CcEnergyStatement := by
  intro V _ _ h s z σ
  unfold amplitudeEnergy SpinGlass.monomialExponent
  apply Finset.sum_congr rfl
  intro k _
  rw [hf V σ k]
  cases k <;> rfl

theorem ccPartition_of_energy (he : CcEnergyStatement) : CcPartitionStatement := by
  intro V _ _ h s z
  unfold partition SpinGlass.monomialPartition
  apply Finset.sum_congr
  · exact congrArg (@Finset.univ (Spin V)) (Subsingleton.elim _ _)
  · exact fun σ _ => congrArg Real.exp (he V h s z σ)

theorem ccWeight_of_energy_partition (he : CcEnergyStatement) (hp : CcPartitionStatement) :
    CcWeightStatement := by
  intro V _ _ h s z σ
  unfold spinWeight SpinGlass.monomialGibbsWeight
  rw [he V h s z σ, hp V h s z]

theorem ccSquare_of_replicas (hf : CcFeaturesStatement) (hw : CcWeightStatement)
    (hr : CcReplicaSquareStatement) : CcSquareStatement := by
  intro V _ _ h s e z
  have pair := hr hf hw V h s e z
  exact pair.1.trans pair.2

theorem ccSlope_of_square (hg : CcGaussianStatement) (hsq : CcSquareStatement)
    (hb : CcMomentBoundStatement) : CcSlopeStatement := by
  intro V _ _ h s e
  refine ⟨(hb hsq V h s e).2.2, ?_⟩
  unfold SpinGlass.monomialVarianceSlope edgeMoment
  rw [hg (Features V)]
  simp only [hsq V h s e]

theorem ccModel_of_leaves (hf : CcFeaturesStatement) (hp : CcPressureAdapterStatement)
    (hr : CcReplicaSquareStatement) (hb : CcMomentBoundStatement) : CcModelStatement := by
  have he := ccEnergy_of_features hf
  have hz := ccPartition_of_energy he
  have hw := ccWeight_of_energy_partition he hz
  exact ⟨hp ccGaussian hz, ccSlope_of_square ccGaussian (ccSquare_of_replicas hf hw hr) hb⟩

end Parisi
