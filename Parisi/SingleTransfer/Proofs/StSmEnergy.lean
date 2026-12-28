module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open Parisi.Local

private theorem dir_apply {I : Type} [Fintype I] [DecidableEq I]
    (D : (I → ℝ) →L[ℝ] ℝ) (v : I → ℝ) :
    D v = ∑ i, v i * D (Pi.single i 1) := by
  have hv : (∑ i, v i • (Pi.single i (1 : ℝ) : I → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc D v = D (∑ i, v i • (Pi.single i (1 : ℝ) : I → ℝ)) := by rw [hv]
    _ = ∑ i, v i * D (Pi.single i 1) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

private theorem energy_le_of_dir {I : Type} [Fintype I] [DecidableEq I]
    (D : (I → ℝ) →L[ℝ] ℝ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ v : I → ℝ, (D v) ^ 2 ≤ sqNorm v * b) :
    ∑ i, (D (Pi.single i 1)) ^ 2 ≤ b := by
  obtain ⟨c, hc⟩ : ∃ c : I → ℝ, ∀ i, c i = D (Pi.single i 1) :=
    ⟨fun i => D (Pi.single i 1), fun i => rfl⟩
  have hsum : ∑ i, (D (Pi.single i 1)) ^ 2 = sqNorm c := by
    unfold sqNorm
    exact Finset.sum_congr rfl fun i _ => by rw [hc i]
  have hDc : D c = sqNorm c := by
    rw [dir_apply D c]
    unfold sqNorm
    exact Finset.sum_congr rfl fun i _ => by rw [hc i, sq]
  have key : (sqNorm c) ^ 2 ≤ sqNorm c * b := by
    have := h c
    rwa [hDc] at this
  rw [hsum]
  have hnn : 0 ≤ sqNorm c := by
    unfold sqNorm
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hb
  · nlinarith

public theorem StSmEnergy : Parisi.StSmEnergyStatement := by
  unfold Parisi.StSmEnergyStatement
  intro I _ _ g x b hb h
  exact energy_le_of_dir (fderiv ℝ g x) b hb h

end Parisi.SingleTransfer.Proofs
