module
public import Parisi.PinCoefficients.Statements.Moment

namespace Parisi.PinCoefficients.Proofs

private lemma profileEnergy_erase {V : Type} [Fintype V] [DecidableEq V]
    (p : Parameters) (K : Profile V) (B : Finset V) (z z' : Noise V) (σ : Spin V)
    (hσ : ∀ x ∈ B, σ x = true)
    (hz : ∀ x, z' (Sum.inl x) = if x ∈ B then 0 else z (Sum.inl x))
    (hr : ∀ e, z' (Sum.inr e) = z (Sum.inr e)) :
    profileEnergy p K z σ =
      profileEnergy p K z' σ + Real.sqrt p.γ * ∑ x ∈ B, z (Sum.inl x) := by
  have hterm : ∀ x : V, Real.sqrt p.γ * z (Sum.inl x) * sign (σ x) =
      Real.sqrt p.γ * z' (Sum.inl x) * sign (σ x) +
        (if x ∈ B then Real.sqrt p.γ * z (Sum.inl x) else 0) := by
    intro x
    rw [hz x]
    by_cases hx : x ∈ B
    · simp [hx, hσ x hx, sign]
    · simp [hx]
  have hsum : ∑ x : V, Real.sqrt p.γ * z (Sum.inl x) * sign (σ x) =
      ∑ x : V, Real.sqrt p.γ * z' (Sum.inl x) * sign (σ x) +
        Real.sqrt p.γ * ∑ x ∈ B, z (Sum.inl x) := by
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  unfold profileEnergy amplitudeEnergy amplitudes
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, feature, hr]
  linarith [hsum]

public theorem PCMomErase : Parisi.PCMomEraseStatement := by
  intro p d L B i e
  refine ⟨Real.sqrt p.γ * ∑ x ∈ B, e.1 (Sum.inl x), fun σ hσ => ?_⟩
  unfold Parisi.PC.Mom.negSet at hσ
  have hall : ∀ x ∈ B, σ x = true := by
    intro x hx
    have h := (Finset.filter_eq_empty_iff.mp hσ) hx
    simpa using h
  have hk := profileEnergy_erase p (torusK d L) B e.1 (Parisi.PC.Mom.erase B e).1 σ hall
    (fun _ => rfl) (fun _ => rfl)
  have hsnd : (Parisi.PC.Mom.erase B e).2 = e.2 := rfl
  dsimp only [Parisi.PC.Mom.removedEnergy, Parisi.Spatial.auxSpin]
  rw [hsnd, hk]
  ring

end Parisi.PinCoefficients.Proofs
