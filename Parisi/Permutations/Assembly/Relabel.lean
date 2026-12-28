module
public import Parisi.Permutations.Statements.Relabel

public section
namespace Parisi
open Local MeasureTheory

theorem permPartitionRelabel_of_energy (hedge : PermEdgeActionStatement)
    (henergy : PermEnergyRelabelStatement) : PermPartitionRelabelStatement := by
  intro p V _ _ K π
  obtain ⟨ρ, hρ⟩ := hedge V π
  refine ⟨Equiv.sumCongr π ρ, fun z => ?_⟩
  let f := fun σ => Real.exp (profileEnergy p (permRelabel K π) (z ∘ Equiv.sumCongr π ρ) σ)
  let e : Equiv.Perm (Spin V) := Equiv.arrowCongr π.symm (Equiv.refl Bool)
  change (∑ σ, f σ) = _
  rw [← Equiv.sum_comp e f]
  unfold partition
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg Real.exp (henergy p V K π ρ hρ z σ)

theorem permLogBound_of_energy (he : PermEnergyBoundStatement)
    (hp : PermPartitionBoundStatement) : PermLogBoundStatement := by
  intro V _ _ a
  obtain ⟨hm, hb⟩ := he V a
  refine ⟨?_, fun z => hp V (amplitudeEnergy a z) _ (hb z)⟩
  unfold partition
  exact Real.measurable_log.comp (Finset.measurable_fun_sum _ fun σ _ => (hm σ).exp)

theorem permLogIntegrable_of_envelope (henv : PermLinearEnvelopeStatement)
    (hb : PermLogBoundStatement) : PermLogIntegrableStatement := by
  intro p V _ _ K
  obtain ⟨hm, hbound⟩ := hb V (amplitudes p K)
  apply (henv (Features V) (Real.log (Fintype.card (Spin V) : ℝ)) (amplitudes p K)).mono'
    hm.aestronglyMeasurable
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbound z

theorem permFreeRelabel_of_partition (hZ : PermPartitionRelabelStatement)
    (hnoise : PermNoiseStatement) (hi : PermLogIntegrableStatement) :
    PermFreeRelabelStatement := by
  intro p V _ _ K π
  obtain ⟨τ, hτ⟩ := hZ p V K π
  have hp := hnoise (Features V) τ
  let f := fun z => Real.log (partition (profileEnergy p (permRelabel K π) z))
  have hf : Integrable f ((iid (Features V)).toMeasure.map (fun z => z ∘ τ)) := by
    rw [hp.map_eq]
    exact hi p V (permRelabel K π)
  have h := integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hp.map_eq] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
  exact congrArg Real.log (hτ z)

end Parisi
