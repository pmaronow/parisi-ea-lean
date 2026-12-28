module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open MeasureTheory
open Parisi Parisi.ST Parisi.ST.Sm Parisi.Local

public theorem StSmDirection : Parisi.StSmDirectionStatement := by
  intro d L Z θ f hS hsq w σ v hI1 hI2 hCS
  obtain ⟨_, hD⟩ := hS
  have hder := (hD w σ v).2
  have hmono : (∫ y, slice Z θ f w σ y ^ 2 ∂μ d L) ≤
      ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L :=
    integral_mono hI1 hI2 (fun y => hsq (rot Z θ w y) σ)
  have hsn : 0 ≤ sqNorm v := by
    unfold sqNorm
    exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  rw [hder, mul_pow]
  unfold majorant
  calc ratio θ ^ 2 * (∫ y, lin v y * slice Z θ f w σ y ∂μ d L) ^ 2
      ≤ ratio θ ^ 2 * (sqNorm v * ∫ y, slice Z θ f w σ y ^ 2 ∂μ d L) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ ≤ ratio θ ^ 2 * (sqNorm v * ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hsn) (sq_nonneg _)
    _ = sqNorm v * (ratio θ ^ 2 * ∫ y, mx f (rot Z θ w y) ^ 2 ∂μ d L) := by ring

end Parisi.SingleTransfer.Proofs
