module
public import Parisi.PinLikelihood.Statements.Pin

namespace Parisi.PinLikelihood.Proofs

open Parisi Parisi.Spatial
open scoped Classical

private theorem plShift_eq_sum {d : Dim} {L : Side} (p : Parameters)
    (B : Finset (Torus d L)) (y : Torus d L) (z : Noise (Torus d L)) :
    plShift p B y z = ∑ e : Edge (Torus d L),
      if y ∉ B ∧ Sum.inr e ∈ incident B ∧ y ∈ e.val then
        amplitudes p (torusK d L) (.inr e) * z (.inr e) else 0 := by
  unfold Parisi.plShift Parisi.Local.lin Parisi.plRow
  rw [Fintype.sum_sum_type]
  simp [ite_mul]

private theorem bondLoss_eq {d : Dim} {L : Side} (p : Parameters)
    (B : Finset (Torus d L)) (z : Noise (Torus d L)) (σ : Spin (Torus d L))
    (h : ∀ e : Edge (Torus d L), (1 - plKeep B e) * (edgeSign σ e - 1) =
      ∑ y : Torus d L, if y ∉ B ∧ Sum.inr e ∈ incident B ∧ y ∈ e.val then
        sign (σ y) - 1 else 0) :
    plBondLoss p B z σ = ∑ e : Edge (Torus d L), ∑ y : Torus d L,
      if y ∉ B ∧ Sum.inr e ∈ incident B ∧ y ∈ e.val then
        amplitudes p (torusK d L) (.inr e) * z (.inr e) * (sign (σ y) - 1) else 0 := by
  unfold Parisi.plBondLoss
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

private theorem fieldGain_eq {d : Dim} {L : Side} (p : Parameters)
    (B : Finset (Torus d L)) (z : Noise (Torus d L)) (σ : Spin (Torus d L)) :
    plFieldGain p B z σ = ∑ e : Edge (Torus d L), ∑ y : Torus d L,
      if y ∉ B ∧ Sum.inr e ∈ incident B ∧ y ∈ e.val then
        amplitudes p (torusK d L) (.inr e) * z (.inr e) * (sign (σ y) - 1) else 0 := by
  unfold Parisi.plFieldGain
  simp only [plShift_eq_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

public theorem plBoundaryIdentity : Parisi.plBoundaryIdentityStatement := by
  unfold Parisi.plBoundaryIdentityStatement
  intro hE p d L B z σ hσ
  unfold Parisi.plEdgeSignStatement at hE
  rw [bondLoss_eq p B z σ (fun e => hE d L B σ hσ e), fieldGain_eq p B z σ]

end Parisi.PinLikelihood.Proofs
