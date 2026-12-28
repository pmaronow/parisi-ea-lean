module
public import Parisi.NearFull.Statements.Factor

namespace Parisi.NearFull.Proofs

private theorem energy_split {V : Type} [Fintype V] [DecidableEq V]
    (p : Parisi.Parameters) (K : Parisi.Profile V) (z : Parisi.Noise V) (σ : Parisi.Spin V) :
    Parisi.profileEnergy p K z σ =
      (∑ i : V, Real.sqrt p.γ * z (.inl i) * Parisi.sign (σ i)) + Parisi.nfBonds p K z σ := by
  unfold Parisi.profileEnergy Parisi.amplitudeEnergy Parisi.nfBonds
  rw [Fintype.sum_sum_type]
  simp only [Parisi.amplitudes, Parisi.feature, Sum.elim_inl, Sum.elim_inr]

public theorem nfFieldSplit : Parisi.nfFieldSplitStatement := by
  unfold Parisi.nfFieldSplitStatement
  intro p U W V _ _ _ _ _ _ e A B z hzero hbond
  unfold Parisi.nfEnergySplit
  intro σ
  have h0 := congrFun hzero (σ ∘ Parisi.nfRight e)
  have hc : (∑ s : U ⊕ W, Real.sqrt p.γ * z (.inl (e s)) * Parisi.sign (σ (e s))) =
      ∑ i : V, Real.sqrt p.γ * z (.inl i) * Parisi.sign (σ i) :=
    Equiv.sum_comp e (fun v => Real.sqrt p.γ * z (.inl v) * Parisi.sign (σ v))
  have hsplit : (∑ i : V, Real.sqrt p.γ * z (.inl i) * Parisi.sign (σ i)) =
      (∑ i : U, Real.sqrt p.γ * (Parisi.nfNoise (Parisi.nfLeft e) z) (.inl i) *
          Parisi.sign ((σ ∘ Parisi.nfLeft e) i)) +
        ∑ j : W, Real.sqrt p.γ * (Parisi.nfNoise (Parisi.nfRight e) z) (.inl j) *
          Parisi.sign ((σ ∘ Parisi.nfRight e) j) := by
    rw [← hc, Fintype.sum_sum_type]
    rfl
  rw [energy_split p B z σ,
    energy_split p A (Parisi.nfNoise (Parisi.nfLeft e) z) (σ ∘ Parisi.nfLeft e),
    hbond σ, h0, hsplit]
  unfold Parisi.nfFieldEnergy
  ring

end Parisi.NearFull.Proofs
