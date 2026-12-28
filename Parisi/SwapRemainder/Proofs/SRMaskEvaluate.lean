module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

open Parisi Parisi.Spatial

variable {d : Parisi.Dim} {L : Parisi.Side}

private theorem srMask_output_eq (N : Parisi.Spatial.Node d L)
    (F : Parisi.Spatial.Form d L) (B : Finset (Parisi.Torus d L))
    (n k : ℕ) (b s : Parisi.Torus d L) (sw : Bool)
    (σ : Parisi.Spatial.Config d L) (hst : sRMaskStable B n k b s)
    (y : Parisi.Torus d L) :
    sRMaskOutput N F B n k b s sw σ y =
      N.input.value (sRMaskMove sw b s y σ) y *
        act (sRTranspose (sRMaskMatrix (sRMaskBase N b s sw σ) F B b s sw σ))
          (sRHits n k B σ) y := by
  unfold sRMaskOutput act
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : sRMaskBad B b s x y
  · simp [sRMaskTest, sRMaskMatrix, sRTranspose, h]
  · have hH : sRHits n k B (sRMaskMove sw b s y σ) x = sRHits n k B σ x :=
      hst sw σ x y h
    simp only [sRMaskTest, sRMaskMatrix, sRMaskBase, sRTranspose, interaction,
      h, hH, ↓reduceIte]
    ring

private theorem srMask_sq_le (c w : ℝ) (hc : |c| ≤ 1) : (c * w) ^ 2 ≤ w ^ 2 := by
  have hc2 : c ^ 2 ≤ 1 := by
    rw [← sq_abs c]
    nlinarith [abs_nonneg c, hc]
  calc (c * w) ^ 2 = c ^ 2 * w ^ 2 := by ring
    _ ≤ 1 * w ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg w)
    _ = w ^ 2 := one_mul _

public theorem SRMaskEvaluate : Parisi.SRMaskEvaluateStatement := by
  unfold Parisi.SRMaskEvaluateStatement
  intro d L N F B n k b s sw σ hst hN D
  have hout : ∀ y, sRMaskOutput N F B n k b s sw σ y =
      N.input.value (sRMaskMove sw b s y σ) y *
        act (sRTranspose D) (sRHits n k B σ) y :=
    fun y => srMask_output_eq N F B n k b s sw σ hst y
  unfold sizeSq
  refine Finset.sum_le_sum fun y _ => ?_
  rw [hout y]
  exact srMask_sq_le _ _ (hN (sRMaskMove sw b s y σ) y)

end Parisi.SwapRemainder.Proofs
