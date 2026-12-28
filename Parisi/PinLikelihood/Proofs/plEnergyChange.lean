module
public import Parisi.PinLikelihood.Statements.Pin

namespace Parisi.PinLikelihood.Proofs

open Parisi

variable {d : Dim} {L : Side}

private theorem plT_inl (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (y : Torus d L) :
    plT p B z (.inl y) = z (.inl y) + (Real.sqrt p.γ)⁻¹ * plShift p B y z :=
  rfl

private theorem plT_inr (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (e : Edge (Torus d L)) :
    plT p B z (.inr e) = plKeep B e * z (.inr e) :=
  rfl

private theorem field_sum (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (σ : Spin (Torus d L)) :
    ∑ y, Real.sqrt p.γ * plT p B z (.inl y) * (sign (σ y) - 1) =
      (∑ y, Real.sqrt p.γ * z (.inl y) * (sign (σ y) - 1)) +
        ∑ y, plShift p B y z * (sign (σ y) - 1) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : Real.sqrt p.γ ≠ 0 := (Real.sqrt_pos.mpr p.hγ).ne'
  have hinv : Real.sqrt p.γ * (Real.sqrt p.γ)⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [plT_inl]
  linear_combination (plShift p B y z * (sign (σ y) - 1)) * hinv

private theorem edge_sum (p : Parameters) (B : Finset (Torus d L)) (z : Noise (Torus d L))
    (σ : Spin (Torus d L)) :
    ∑ e : Edge (Torus d L), amplitudes p (torusK d L) (.inr e) * plT p B z (.inr e) *
        (edgeSign σ e - 1) =
      (∑ e : Edge (Torus d L), amplitudes p (torusK d L) (.inr e) * z (.inr e) *
        (edgeSign σ e - 1)) -
      ∑ e : Edge (Torus d L), amplitudes p (torusK d L) (.inr e) * z (.inr e) *
        ((1 - plKeep B e) * (edgeSign σ e - 1)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [plT_inr]
  ring

public theorem plEnergyChange : Parisi.plEnergyChangeStatement := by
  unfold Parisi.plEnergyChangeStatement
  intro hcent
  unfold Parisi.plCenteredEnergyStatement at hcent
  intro p d L B z σ
  dsimp only
  have h1 := hcent p d L z σ
  have h2 := hcent p d L (plT p B z) σ
  have hf := field_sum p B z σ
  have he := edge_sum p B z σ
  unfold plBondLoss plFieldGain
  linarith

end Parisi.PinLikelihood.Proofs
