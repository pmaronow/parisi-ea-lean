module
public import Parisi.Concavity.Statements.Calculus

namespace Parisi.Concavity.Proofs

open Set

private theorem cc_segment_mem {V : Type} (s w : Parisi.Edge V → ℝ)
    (hs : ∀ e, 0 ≤ s e) (hw : ∀ e, 0 ≤ w e) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∀ e, 0 ≤ (1 - r) * s e + r * w e := by
  intro e
  exact add_nonneg (mul_nonneg (by linarith [hr.2]) (hs e)) (mul_nonneg hr.1 (hw e))

private theorem cc_lineMap_apply {V : Type} (s w : Parisi.Edge V → ℝ) (r : ℝ) :
    (AffineMap.lineMap s w : ℝ →ᵃ[ℝ] (Parisi.Edge V → ℝ)) r =
      fun e => (1 - r) * s e + r * w e := by
  funext e
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

public theorem CcLine : Parisi.CcLineStatement := by
  intro hc V _ _ h s w hh hs hw
  have hF := hc V h hh
  have hsub : Icc (0 : ℝ) 1 ⊆
      (AffineMap.lineMap s w : ℝ →ᵃ[ℝ] (Parisi.Edge V → ℝ)) ⁻¹'
        {t : Parisi.Edge V → ℝ | ∀ e, 0 ≤ t e} := by
    intro r hr
    show ∀ e, 0 ≤ (AffineMap.lineMap s w : ℝ →ᵃ[ℝ] (Parisi.Edge V → ℝ)) r e
    rw [cc_lineMap_apply]
    exact cc_segment_mem s w hs hw r hr
  have hcv := (hF.comp_affineMap
    (AffineMap.lineMap s w : ℝ →ᵃ[ℝ] (Parisi.Edge V → ℝ))).subset hsub (convex_Icc 0 1)
  have hfun : (Parisi.Local.free h ∘
      (AffineMap.lineMap s w : ℝ →ᵃ[ℝ] (Parisi.Edge V → ℝ))) =
      fun r => Parisi.Local.free h (fun e => (1 - r) * s e + r * w e) := by
    funext r
    simp only [Function.comp_apply]
    rw [cc_lineMap_apply]
  rw [hfun] at hcv
  exact hcv

end Parisi.Concavity.Proofs
