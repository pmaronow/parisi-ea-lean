module
public import Parisi.SingleTransfer.Statements.Smoothing

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff

private theorem translate_fderiv_apply {I : Type} [Fintype I] (F : (I → ℝ) → ℝ)
    (hF : ContDiff ℝ ∞ F) (w v : I → ℝ) :
    fderiv ℝ (fun h => F (w + h)) 0 v = fderiv ℝ F w v := by
  have hd : DifferentiableAt ℝ F (w + 0) := (hF.differentiable (by simp)) (w + 0)
  have hc : HasFDerivAt (fun h : I → ℝ => w + h) (ContinuousLinearMap.id ℝ (I → ℝ)) 0 :=
    (hasFDerivAt_id (0 : I → ℝ)).const_add w
  have hcomp : HasFDerivAt (fun h => F (w + h))
      ((fderiv ℝ F (w + 0)).comp (ContinuousLinearMap.id ℝ (I → ℝ))) 0 :=
    hd.hasFDerivAt.comp (0 : I → ℝ) hc
  rw [hcomp.fderiv]
  simp

public theorem StSmTransport : Parisi.StSmTransportStatement := by
  intro I _ H T hHT hT
  have hH0 : ∀ h, H h = T 0 h := by
    intro h
    have h' := hHT 0 h
    rw [zero_add] at h'
    exact h'
  have hHeq : H = T 0 := funext hH0
  have hTw : ∀ w, T w = fun h => T 0 (w + h) := by
    intro w
    funext h
    rw [← hHT w h, hHeq]
  have hS : ContDiff ℝ ∞ H := by
    rw [hHeq]
    exact hT 0
  refine ⟨hS, ?_⟩
  intro w v
  have h1 : fderiv ℝ H w v = fderiv ℝ (T 0) w v := by
    rw [hHeq]
  have h2 : fderiv ℝ (T w) 0 v = fderiv ℝ (fun h => T 0 (w + h)) 0 v := by
    rw [hTw w]
  rw [h1, h2, translate_fderiv_apply (T 0) (hT 0) w v]

end Parisi.SingleTransfer.Proofs
