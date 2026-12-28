-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK008

open Filter Set Metric Asymptotics
open scoped Topology

theorem main : SpinGlass.BP.GK.ProductDerivative := by
  unfold SpinGlass.BP.GK.ProductDerivative
  intro E _ _ s i j F D B hD hB hBc z hz
  have hz' := Set.mem_prod.1 hz
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_

  have hE := Asymptotics.isLittleO_iff.1 (hasFDerivWithinAt_iff_isLittleO.1 (hD z hz))
    (half_pos hc)
  obtain ⟨δE, hδE, hEball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hE)

  obtain ⟨δB, hδB, hBball⟩ := Metric.continuousWithinAt_iff.1 (hBc z hz) (c / 2) (half_pos hc)
  set r : ℝ := min δB δE with hr_def
  have hr : 0 < r := lt_min hδB hδE
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨r, hr, fun w hw hwP => ?_⟩)
  have hwP' := Set.mem_prod.1 hwP
  have hdt : dist w.1 z.1 < r :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hw
  have hde : dist w.2 z.2 < r :=
    lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hw

  have hsmall : ∀ x : ℝ, dist x z.1 < r → dist (x, w.2) z < δB := by
    intro x hx
    rw [Prod.dist_eq]
    exact lt_of_lt_of_le (max_lt hx hde) (min_le_left _ _)
  have htb : ‖F (w.1, w.2) - F (z.1, w.2) - B z * (w.1 - z.1)‖ ≤ c / 2 * ‖w.1 - z.1‖ := by
    have hf : ∀ x ∈ Icc i j ∩ Metric.ball z.1 r,
        HasDerivWithinAt (fun y ↦ F (y, w.2) - B z * y) (B (x, w.2) - B z * 1)
          (Icc i j ∩ Metric.ball z.1 r) x := by
      intro x hx
      have h1 := hB (x, w.2) (Set.mk_mem_prod hx.1 hwP'.2)
      exact (h1.mono inter_subset_left).sub ((hasDerivWithinAt_id x _).const_mul (B z))
    have hbd : ∀ x ∈ Icc i j ∩ Metric.ball z.1 r, ‖B (x, w.2) - B z * 1‖ ≤ c / 2 := by
      intro x hx
      have hxr : dist x z.1 < r := Metric.mem_ball.1 hx.2
      rw [mul_one, ← dist_eq_norm]
      exact (hBball (Set.mk_mem_prod hx.1 hwP'.2) (hsmall x hxr)).le
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
      ((convex_Icc i j).inter (convex_ball z.1 r))
      (xs := ⟨hz'.1, Metric.mem_ball_self hr⟩)
      (ys := ⟨hwP'.1, Metric.mem_ball.2 hdt⟩)
    have e2 : F (w.1, w.2) - F (z.1, w.2) - B z * (w.1 - z.1)
        = (F (w.1, w.2) - B z * w.1) - (F (z.1, w.2) - B z * z.1) := by ring
    rw [e2]
    exact key

  have hEw : ‖F (z.1, w.2) - F z - D z (w.2 - z.2)‖ ≤ c / 2 * ‖w.2 - z.2‖ :=
    hEball (lt_of_lt_of_le hde (min_le_right _ _)) hwP'.2

  have hL : ((1 : ℝ →L[ℝ] ℝ).smulRight (B z)).coprod (D z) (w - z)
      = B z * (w.1 - z.1) + D z (w.2 - z.2) := by
    simp [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply, mul_comm]
  have hsplit : F w - F z - ((1 : ℝ →L[ℝ] ℝ).smulRight (B z)).coprod (D z) (w - z)
      = (F (w.1, w.2) - F (z.1, w.2) - B z * (w.1 - z.1))
        + (F (z.1, w.2) - F z - D z (w.2 - z.2)) := by
    rw [hL]
    have hw' : F (w.1, w.2) = F w := rfl
    rw [hw']
    ring
  have h1 := norm_fst_le (w - z)
  have h2 := norm_snd_le (w - z)
  rw [Prod.fst_sub] at h1
  rw [Prod.snd_sub] at h2
  have ha := mul_le_mul_of_nonneg_left h1 (by linarith [half_pos hc] : (0 : ℝ) ≤ c / 2)
  have hb := mul_le_mul_of_nonneg_left h2 (by linarith [half_pos hc] : (0 : ℝ) ≤ c / 2)
  rw [hsplit]
  calc ‖(F (w.1, w.2) - F (z.1, w.2) - B z * (w.1 - z.1))
        + (F (z.1, w.2) - F z - D z (w.2 - z.2))‖
      ≤ ‖F (w.1, w.2) - F (z.1, w.2) - B z * (w.1 - z.1)‖
        + ‖F (z.1, w.2) - F z - D z (w.2 - z.2)‖ := norm_add_le _ _
    _ ≤ c / 2 * ‖w.1 - z.1‖ + c / 2 * ‖w.2 - z.2‖ := add_le_add htb hEw
    _ ≤ c / 2 * ‖w - z‖ + c / 2 * ‖w - z‖ := add_le_add ha hb
    _ = c * ‖w - z‖ := by ring

end SpinGlass.W.GK008
