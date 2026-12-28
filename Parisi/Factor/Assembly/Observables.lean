module
public import Parisi.Factor.Statements.Observables

@[expose] public section
namespace Parisi
open Local

theorem faSpinData_of_average (eval : faEvaluateStatement) (um : faUMeasStatement)
    (val : faFiniteValueStatement) (means : faReplicaMeanMeasStatement)
    (avg : faAverageStatement) : faSpinDataStatement := by
  intro V _ _ p K n F Q hj i
  have h := val V n K F i (um V n) (eval V n K F i)
  exact ⟨h, avg V p K Q _ hj h (means V _ hj.2.1 h)⟩

theorem faGrowth_of_bound (lip : faL1LipStatement) (bound : faLocalBoundStatement) :
    faGrowthStatement := by
  intro V _ _ p K i M φ hM hφ
  refine ⟨M * (Real.sqrt p.γ + ∑ j, Real.sqrt (p.t * K i j)), ?_⟩
  intro z σ
  have h := lip M φ hM hφ (Real.sqrt p.γ * gaugeNoise σ z (Sum.inl i))
    (faY p K (gaugeNoise σ z) i) 0 0
  rw [sub_zero, sub_zero] at h
  rw [mul_assoc]
  have h' := h.trans (mul_le_mul_of_nonneg_left (bound V p K i z σ) hM)
  exact (norm_le_norm_sub_add _ (φ 0 0)).trans
    ((add_le_add_left h' _).trans_eq (add_comm _ _))

theorem faFieldData_of_growth (lip : faL1LipStatement) (meas : faFieldMeasStatement)
    (growth : faGrowthStatement) (marginal : faMarginalL1Statement) :
    faFieldDataStatement := by
  intro hG V _ _ p K M φ Q P hj hM hφ i
  have hm := meas V p K i M φ hM (lip M φ hM hφ)
  obtain ⟨D, hd⟩ := growth V p K i M φ hM hφ
  exact ⟨hm, marginal V Q P _ ‖φ 0 0‖ D hj.2.1 hj.2.2.1 hm (hG.2.1 _ 1) hd,
    fun z => ⟨_, hd z⟩⟩

end Parisi
