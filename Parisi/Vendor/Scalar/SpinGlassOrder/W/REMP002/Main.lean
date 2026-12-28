-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.REMP.Statements
public import Parisi.Vendor.Scalar.SKMB.Paper.Hyperbolic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.REMP002

open MeasureTheory Set
open SpinGlass SpinGlass.BP

noncomputable section

private def normIntegrand (u : ℝ) (z : ℝ) : ℝ := Real.tanh (Real.sqrt u * z) ^ 2 / u

private lemma continuous_tanh_real : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (Paper.hasDerivAt_tanh x).continuousAt

private lemma continuous_normIntegrand (u : ℝ) : Continuous (normIntegrand u) := by
  unfold normIntegrand
  exact ((continuous_tanh_real.comp (continuous_const.mul continuous_id)).pow 2).div_const u

private lemma integrable_normIntegrand {u : ℝ} (hu : 0 < u) :
    Integrable (normIntegrand u) standardNormal := by
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal
    infer_instance
  refine Integrable.of_bound (continuous_normIntegrand u).aestronglyMeasurable (1 / u)
    (ae_of_all _ fun z => ?_)
  unfold normIntegrand
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hu.le)]
  exact div_le_div_of_nonneg_right (Paper.tanh_sq_lt_one _).le hu.le

private lemma tanh_sq_abs (s : ℝ) : Real.tanh |s| ^ 2 = Real.tanh s ^ 2 := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, Real.tanh_neg, neg_sq]

private lemma normIntegrand_eq {u : ℝ} (hu : 0 < u) {z : ℝ} (hz : z ≠ 0) :
    normIntegrand u z = z ^ 2 * (Real.tanh (Real.sqrt u * |z|) / (Real.sqrt u * |z|)) ^ 2 := by
  have hz' : 0 < |z| := abs_pos.mpr hz
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hden : (Real.sqrt u * |z|) ^ 2 = u * z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu.le, sq_abs]
  have hnum : Real.tanh (Real.sqrt u * z) ^ 2 = Real.tanh (Real.sqrt u * |z|) ^ 2 := by
    rw [← tanh_sq_abs (Real.sqrt u * z), abs_mul, abs_of_pos hsu]
  unfold normIntegrand
  rw [div_pow, hden, hnum]
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp

private lemma normIntegrand_anti
    (hTan : AntitoneOn (fun x : ℝ => Real.tanh x / x) (Ioi 0))
    {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (z : ℝ) :
    normIntegrand w z ≤ normIntegrand v z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [normIntegrand]
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  have hz' : 0 < |z| := abs_pos.mpr hz
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have ha : 0 < Real.sqrt v * |z| := mul_pos hsv hz'
  have hb : 0 < Real.sqrt w * |z| := mul_pos hsw hz'
  have hab : Real.sqrt v * |z| ≤ Real.sqrt w * |z| :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hvw) hz'.le
  have hanti : Real.tanh (Real.sqrt w * |z|) / (Real.sqrt w * |z|) ≤
      Real.tanh (Real.sqrt v * |z|) / (Real.sqrt v * |z|) :=
    hTan ha hb hab
  have hnonneg : 0 ≤ Real.tanh (Real.sqrt w * |z|) / (Real.sqrt w * |z|) :=
    div_nonneg (Paper.tanh_nonneg hb.le) hb.le
  have hsq : (Real.tanh (Real.sqrt w * |z|) / (Real.sqrt w * |z|)) ^ 2 ≤
      (Real.tanh (Real.sqrt v * |z|) / (Real.sqrt v * |z|)) ^ 2 :=
    pow_le_pow_left₀ hnonneg hanti 2
  rw [normIntegrand_eq hw hz, normIntegrand_eq hv hz]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg z)

private lemma tanhSquareAverage_div_eq (u : ℝ) :
    WIT.tanhSquareAverage u / u = ∫ z, normIntegrand u z ∂standardNormal := by
  unfold normIntegrand WIT.tanhSquareAverage scalarGaussianHeat
  rw [integral_div]
  simp only [zero_add]

theorem main : SpinGlass.BP.REMP.TanhSquareAverageDivVarianceAntitone := by
  unfold SpinGlass.BP.REMP.TanhSquareAverageDivVarianceAntitone
  intro hTan
  unfold SpinGlass.BP.REMP.TanhDivArgumentAntitone at hTan
  intro v hv w hw hvw
  have hv' : (0 : ℝ) < v := hv
  have hw' : (0 : ℝ) < w := hw
  dsimp only
  rw [tanhSquareAverage_div_eq w, tanhSquareAverage_div_eq v]
  exact integral_mono (integrable_normIntegrand hw') (integrable_normIntegrand hv')
    (fun z => normIntegrand_anti hTan hv' hvw z)

end

end SpinGlass.W.REMP002
