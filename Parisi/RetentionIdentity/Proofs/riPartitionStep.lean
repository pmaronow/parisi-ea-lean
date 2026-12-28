module
public import Parisi.RetentionIdentity.Statements.Transport

namespace Parisi.RetentionIdentity.Proofs

open Parisi

private theorem energy_reindex {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (p : Parameters) (e : V ≃ W) (K : Profile W)
    (d : Features V ≃ Features W)
    (hamp : ∀ b : Features V,
      amplitudes p (fun i j => K (e i) (e j)) b = amplitudes p K (d b))
    (hfeat : ∀ (σ : Spin W) (b : Features V), feature (σ ∘ e) b = feature σ (d b))
    (z : Noise W) (τ : Spin W) :
    profileEnergy p (fun i j => K (e i) (e j)) (z ∘ d) (τ ∘ e) =
      profileEnergy p K z τ := by
  unfold profileEnergy amplitudeEnergy
  rw [← Equiv.sum_comp d (fun c => amplitudes p K c * z c * feature τ c)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [Function.comp_apply, hamp, hfeat]

private theorem partition_reindex {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (p : Parameters) (e : V ≃ W) (K : Profile W)
    (d : Features V ≃ Features W)
    (hamp : ∀ b : Features V,
      amplitudes p (fun i j => K (e i) (e j)) b = amplitudes p K (d b))
    (hfeat : ∀ (σ : Spin W) (b : Features V), feature (σ ∘ e) b = feature σ (d b))
    (z : Noise W) :
    partition (profileEnergy p (fun i j => K (e i) (e j)) (z ∘ d)) =
      partition (profileEnergy p K z) := by
  unfold partition
  symm
  exact Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool)) _ _
    (fun τ => congrArg Real.exp (energy_reindex p e K d hamp hfeat z τ).symm)

public theorem riPartitionStep : Parisi.riPartitionStepStatement := by
  unfold Parisi.riPartitionStepStatement Parisi.riPartitionStatement
  intro hcol V W _ _ _ _ p e K
  unfold Parisi.riColumnsStatement at hcol
  obtain ⟨d, hamp, hfeat⟩ := hcol V W e
  exact ⟨d, fun z => partition_reindex p e K d (hamp p K) hfeat z⟩

end Parisi.RetentionIdentity.Proofs
