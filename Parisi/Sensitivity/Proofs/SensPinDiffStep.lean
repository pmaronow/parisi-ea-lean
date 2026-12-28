module
public import Parisi.Sensitivity.Statements.Site

namespace Parisi.Sensitivity.Proofs

open Parisi

private theorem pinEnergy_hasDerivAt (hAxis : Parisi.SensAxisStatement) (p : Parisi.Parameters)
    (V : Type) [Fintype V] [DecidableEq V] (K : Parisi.Profile V) (i : V)
    (z : Parisi.Noise V) (x : ℝ) (σ : Parisi.Spin V) :
    HasDerivAt (fun y => Parisi.profileEnergy p K (Parisi.sensPin p i y z) σ)
      (Parisi.sign (σ i)) x := by
  have h1 := hAxis V (Parisi.amplitudes p K) z (Sum.inl i) σ (x / Real.sqrt p.γ)
  have hdiv : HasDerivAt (fun y : ℝ => y / Real.sqrt p.γ) (1 / Real.sqrt p.γ) x :=
    (hasDerivAt_id' x).div_const _
  have h2 := h1.comp x hdiv
  have hs : Real.sqrt p.γ ≠ 0 := (Real.sqrt_pos.mpr p.hγ).ne'
  have ha : Parisi.amplitudes p K (Sum.inl i) = Real.sqrt p.γ := rfl
  have hf : Parisi.feature σ (Sum.inl i) = Parisi.sign (σ i) := rfl
  have hd : Parisi.amplitudes p K (Sum.inl i) * Parisi.feature σ (Sum.inl i)
      * (1 / Real.sqrt p.γ) = Parisi.sign (σ i) := by
    rw [ha, hf]
    field_simp
  exact h2.congr_deriv hd

private theorem pinPartition_hasDerivAt (hAxis : Parisi.SensAxisStatement)
    (p : Parisi.Parameters) (V : Type) [Fintype V] [DecidableEq V] (K : Parisi.Profile V)
    (i : V) (z : Parisi.Noise V) (x : ℝ) :
    HasDerivAt (fun y => Parisi.partition (Parisi.profileEnergy p K (Parisi.sensPin p i y z)))
      (∑ σ : Parisi.Spin V,
        Real.exp (Parisi.profileEnergy p K (Parisi.sensPin p i x z) σ) * Parisi.sign (σ i)) x := by
  unfold Parisi.partition
  exact HasDerivAt.fun_sum (fun σ _ => (pinEnergy_hasDerivAt hAxis p V K i z x σ).exp)

private theorem pinMag_eq (p : Parisi.Parameters) (V : Type) [Fintype V] [DecidableEq V]
    (K : Parisi.Profile V) (i : V) (z : Parisi.Noise V) (x : ℝ) :
    Parisi.sensMag (Parisi.amplitudes p K) (Sum.inl i) (Parisi.sensPin p i x z) =
      (∑ σ : Parisi.Spin V,
        Real.exp (Parisi.profileEnergy p K (Parisi.sensPin p i x z) σ) * Parisi.sign (σ i)) /
        Parisi.partition (Parisi.profileEnergy p K (Parisi.sensPin p i x z)) := by
  have hf : ∀ σ : Parisi.Spin V, Parisi.feature σ (Sum.inl i) = Parisi.sign (σ i) :=
    fun σ => rfl
  unfold Parisi.sensMag Parisi.sensThermal
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [Parisi.Local.spinWeight, Parisi.profileEnergy, hf]
  ring

public theorem SensPinDiffStep : Parisi.SensPinDiffStepStatement := by
  intro hAxis hK
  unfold Parisi.Contracts.SpinKernelStatement at hK
  intro p V _ _ K i z h
  have hpos : 0 < Parisi.partition (Parisi.profileEnergy p K (Parisi.sensPin p i h z)) :=
    (hK.1 V (Parisi.profileEnergy p K (Parisi.sensPin p i h z))).1
  have hd := (pinPartition_hasDerivAt hAxis p V K i z h).log hpos.ne'
  unfold Parisi.sensLog
  rw [pinMag_eq p V K i z h]
  exact hd

end Parisi.Sensitivity.Proofs
