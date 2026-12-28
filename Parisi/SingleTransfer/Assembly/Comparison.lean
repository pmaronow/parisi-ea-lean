module
public import Parisi.SingleTransfer.Statements.Comparison

public section
open MeasureTheory Filter Set Topology
namespace Parisi
open Spatial Parisi.ST Local

theorem StSmooth_of_spreads (identify : StIdentifyStatement) (marginal : StMarginalStatement)
    (stable : StStableStatement) (reg : StRegularDataStatement) (orb : StOrbitStatement)
    (condLaw : StAtPlusStatement) (energy : StEnergyStatement) (scoreB : StScoreStatement)
    (pathB : StBoundedPathStatement) (interp : StInterpolationStatement)
    (cancel : StCancelStatement) : StSmoothStatement := by
  intro bl gauge geo p d L ha hp Z f b active use regular
  have hid := identify p d L ha hp
  have hm := marginal p d L hid
  have hplus := condLaw p d L hp hm
  obtain ⟨S, u, hB, hM, hG, hE, he, hA, hmean⟩ :=
    orb geo gauge p hp (stable geo p d L hp) Z f b active use regular
  have hn : 0 < nSites d L := Nat.cast_pos.mpr Fintype.card_pos
  have hk : 0 ≤ kappa d := (Real.exp_pos _).le
  have step := interp pathB p ha hp S (sumBound Z b) (nSites d L * kappa d) hM hB
    hA (mul_nonneg hn.le hk) fun s hs => by
      have h := hplus s hs
      have hS := energy bl p hm s hs h S u hB hG hE
      rw [he] at hS
      exact ⟨hS, scoreB bl p d L ha s h⟩
  have h0 := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  rw [hmean 1 h1, hmean 0 h0, hid 1 h1 f (reg regular).1 regular.1,
    hid 0 h0 f (reg regular).1 regular.1] at step
  exact cancel _ _ _ _ _ _ hn hk (Nat.cast_nonneg _) (reg regular).2.2 step

theorem StBounded_of_rotation (choice : StChoiceStatement) (smoothing : StSmoothingStatement)
    (wm : StWeightMeasStatement) (rotate : StRotationStatement)
    (tri : StTriangleStatement) : StBoundedStatement := by
  intro g p d L ha hsm Z f hZ hu hf hb
  obtain ⟨hθ, hsq⟩ := choice d
  obtain ⟨hu', b, hreg, hsmall⟩ := smoothing g Z (angle d) f hθ hf hb hu
  have h := hsm Z (stSmooth Z (angle d) f) b hZ hu' hreg
  rw [hsq] at h
  have diff := fun s hs => rotate g p ha Z (angle d) s f hθ hs (wm p d L ha s) hf hb
  exact tri _ _ _ _ _ _ _ _ _ hθ.1 (Real.sqrt_nonneg _) hsmall h
    (diff 1 (right_mem_Icc.mpr zero_le_one)) (diff 0 (left_mem_Icc.mpr zero_le_one))

theorem StUnclip_of_tendsto (w : StWeightStatement) (wm : StWeightMeasStatement)
    (choice : StChoiceStatement) (clipB : StClipStatement)
    (dom : StMaxIntegrableStatement) (lim : StClipLimitStatement) : StUnclipStatement := by
  intro p d L ha hb Z f hZ hu hf hi
  have hlim := fun s => (lim p s f (wm p d L ha s) (w p s) hf (dom f hf hi).2).2
  apply le_of_tendsto ((hlim 1).sub (hlim 0)).abs
  refine Eventually.of_forall fun n => ?_
  obtain ⟨hu', hm', hb', hle⟩ := clipB Z f hu hf hi n
  have hc : 0 ≤ cost p := add_nonneg zero_le_one (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
  exact (hb Z (stClip f n) hZ hu' hm' hb').trans
    (mul_le_mul_of_nonneg_left hle (mul_nonneg
      (mul_nonneg hc (choice d).1.1.le) (Real.sqrt_nonneg _)))

theorem StFixed_of_measurable (sm : StSmoothStatement) (bd : StBoundedStatement)
    (uc : StUnclipStatement) (data : StFirstDataStatement) (ev : StSampleEvalStatement) :
    StFixedStatement := by
  intro bl g gauge geo p d L ha hp Z F hF h1 hu hZ
  change Integrable (fun w => Spatial.envelope 1 F w ^ 2) (μ d L) → _
  intro hi
  have hf := uc p d L ha (bd g p d L ha (sm bl gauge geo p d L ha hp))
  obtain ⟨hm, huse, he⟩ := data Z F hF h1 hu
  rw [ev p .auxiliary F h1 hF hi, ev p .original F h1 hF hi, he]
  rw [he] at hi
  exact hf Z (firstSpin F) hZ huse hm hi

end Parisi
