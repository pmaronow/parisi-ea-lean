module
public import Parisi.Gauge.Statements.Action

namespace Parisi.Gauge.Proofs

open Parisi
open Parisi.Local

private theorem amplitudeEnergy_continuous_gw {V : Type} [Fintype V] [DecidableEq V]
    (a : Noise V) (σ : Spin V) :
    Continuous (fun z : Noise V => amplitudeEnergy a z σ) := by
  unfold amplitudeEnergy
  fun_prop

private theorem partition_continuous_gw {V : Type} [Fintype V] [DecidableEq V]
    (a : Noise V) :
    Continuous (fun z : Noise V => partition (amplitudeEnergy a z)) := by
  unfold partition
  exact continuous_finsetSum _ fun σ _ => (amplitudeEnergy_continuous_gw a σ).rexp

public theorem GaugeWeights : Parisi.GaugeWeightsStatement := by
  intro V _ _ a hZ
  refine ⟨hZ, ?_, ?_, ?_⟩
  · intro σ
    unfold spinWeight
    exact Continuous.div (amplitudeEnergy_continuous_gw a σ).rexp (partition_continuous_gw a)
      (fun z => (hZ z).ne')
  · intro z σ
    unfold spinWeight
    refine ⟨div_pos (Real.exp_pos _) (hZ z), ?_⟩
    refine (div_le_one (hZ z)).2 ?_
    unfold partition
    exact Finset.single_le_sum (fun τ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)
  · intro z
    unfold spinWeight
    rw [← Finset.sum_div]
    exact div_self (hZ z).ne'

end Parisi.Gauge.Proofs
