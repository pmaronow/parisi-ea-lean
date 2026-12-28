module
public import Parisi.TorusProfile.Statements.Energy

namespace Parisi.TorusProfile.Proofs

private theorem tpSplitEnergy_site (p : Parisi.Parameters) {V : Type} [Fintype V]
    [DecidableEq V] (K : Parisi.Profile V) (z : Parisi.Noise V) (σ : Parisi.Spin V) (x : V) :
    Parisi.amplitudes p K (Sum.inl x) * z (Sum.inl x) * Parisi.feature σ (Sum.inl x) =
      Real.sqrt p.γ * z (Sum.inl x) * Parisi.sign (σ x) := by
  simp only [Parisi.amplitudes, Parisi.feature, Sum.elim_inl]

public theorem tpSplitEnergy : Parisi.tpSplitEnergyStatement := by
  intro V _ _ p K z σ
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun x _ => tpSplitEnergy_site p K z σ x)) rfl

end Parisi.TorusProfile.Proofs
