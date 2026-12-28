module
public import Parisi.ScheduleBounds.Statements.Scalar

namespace Parisi.ScheduleBounds.Proofs

private lemma sb_inv_bound (s v w : ℝ) (hs : 0 < s) (h : s * v ≤ w) :
    v ≤ s⁻¹ * w := by
  have h' : s⁻¹ * (s * v) ≤ s⁻¹ * w :=
    mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le
  rwa [inv_mul_cancel_left₀ hs.ne'] at h'

public theorem sbScaleCancel : Parisi.sbScaleCancelStatement := by
  unfold Parisi.sbScaleCancelStatement
  intro t D s v p ht hs hv h1 h2
  have htp : 0 < Real.rpow t (p : ℝ) := Real.rpow_pos_of_pos ht _
  have hsub : Real.rpow t ((D : ℝ) - (p : ℝ))
      = Real.rpow t D / Real.rpow t (p : ℝ) :=
    Real.rpow_sub ht D (p : ℝ)
  have hv' : v ≤ s⁻¹ * Real.rpow t (p : ℝ) := sb_inv_bound s v _ hs h2
  rw [hsub, ← mul_div_assoc, div_le_iff₀ htp]
  linarith
end Parisi.ScheduleBounds.Proofs
