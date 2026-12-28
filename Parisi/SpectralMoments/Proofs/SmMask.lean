module
public import Parisi.SpectralMoments.Statements.Moments

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

variable {d : Dim} {L : Side}

private theorem sm_mask_term (A : Finset (Torus d L)) (c : Torus d L → ℂ)
    (f : Torus d L → ℂ) (g : Torus d L → ℂ) (k : Torus d L)
    (hk : g k = if k ∈ A then c k * f k else 0) :
    ‖g k‖ ^ 2 = if k ∈ A then ‖c k‖ ^ 2 * ‖f k‖ ^ 2 else 0 := by
  rw [hk]
  by_cases h : k ∈ A
  · simp only [h, ite_true, norm_mul, mul_pow]
  · simp only [h, ite_false, norm_zero]
    exact zero_pow two_ne_zero

public theorem SmMask : Parisi.SmMaskStatement := by
  intro d L hs A c v y hy
  have hpar : ∑ k, ‖ft y k‖ ^ 2 = mean (fun x => y x ^ 2) := hs.2.1 y
  rw [← hpar]
  calc ∑ k, ‖ft y k‖ ^ 2
      = ∑ k, (if k ∈ A then ‖c k‖ ^ 2 * ‖ft v k‖ ^ 2 else 0) :=
        Finset.sum_congr rfl fun k _ => sm_mask_term A c (ft v) (ft y) k (hy k)
    _ = ∑ k ∈ Finset.univ ∩ A, ‖c k‖ ^ 2 * ‖ft v k‖ ^ 2 :=
        Finset.sum_ite_mem _ _ _
    _ = ∑ k ∈ A, ‖c k‖ ^ 2 * ‖ft v k‖ ^ 2 := by
        rw [Finset.univ_inter]

end Parisi.SpectralMoments.Proofs
