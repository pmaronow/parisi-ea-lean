-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK013

open MeasureTheory Set Filter
open scoped NNReal

noncomputable section

instance isProbabilityMeasure_standardGaussianVector (V : Type) [Fintype V] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector SpinGlass.standardNormal
  infer_instance

def tiltDen (V : Type) [Fintype V] (a : ℝ) (h : (V → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ z, Real.exp (t * a * h z) ∂SpinGlass.standardGaussianVector V

def tiltNum (V : Type) [Fintype V] (a : ℝ) (h : (V → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ z, h z * Real.exp (t * a * h z) ∂SpinGlass.standardGaussianVector V

theorem exp_tilt_le {M s a t h : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 2) (hh : |h| ≤ M * s) :
    Real.exp (t * a * h) ≤ Real.exp (2 * M * s) := by
  apply Real.exp_le_exp.mpr
  have ha1 : |a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have hMs : 0 ≤ M * s := mul_nonneg hM hs
  have hab : |t * a * h| ≤ 2 * M * s := by
    rw [abs_mul, abs_mul]
    calc |t| * |a| * |h| ≤ 2 * 1 * (M * s) := by gcongr
      _ = 2 * M * s := by ring
  exact (le_abs_self _).trans hab

theorem norm_numer_le {M s a t h : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 2) (hh : |h| ≤ M * s) :
    ‖h * Real.exp (t * a * h)‖ ≤ M * Real.exp ((2 * M + 1) * s) := by
  have hE := exp_tilt_le hM hs ha ht hh
  have hs' : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hmul : s * Real.exp (2 * M * s) ≤ Real.exp ((2 * M + 1) * s) := by
    calc s * Real.exp (2 * M * s) ≤ Real.exp s * Real.exp (2 * M * s) :=
          mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le
      _ = Real.exp ((2 * M + 1) * s) := by rw [← Real.exp_add]; congr 1; ring
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos (t * a * h)).le]
  calc |h| * Real.exp (t * a * h) ≤ (M * s) * Real.exp (2 * M * s) :=
        mul_le_mul hh hE (Real.exp_pos _).le (mul_nonneg hM hs)
    _ = M * (s * Real.exp (2 * M * s)) := by ring
    _ ≤ M * Real.exp ((2 * M + 1) * s) := mul_le_mul_of_nonneg_left hmul hM

theorem norm_deriv_le {M s a t h : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 2) (hh : |h| ≤ M * s) :
    ‖a * (h * Real.exp (t * a * h))‖ ≤ M * Real.exp ((2 * M + 1) * s) := by
  have ha1 : |a| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  rw [norm_mul, Real.norm_eq_abs]
  calc |a| * ‖h * Real.exp (t * a * h)‖ ≤ 1 * (M * Real.exp ((2 * M + 1) * s)) :=
        mul_le_mul ha1 (norm_numer_le hM hs ha ht hh) (norm_nonneg _) zero_le_one
    _ = M * Real.exp ((2 * M + 1) * s) := one_mul _

theorem abs_scaled_increment_le {V : Type} [Fintype V] {L : NNReal} {F : (V → ℝ) → ℝ}
    (hF : LipschitzWith L F) {ρ R : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) R) (x z : V → ℝ) :
    |F (x + fun i ↦ Real.sqrt ρ * z i) - F x| ≤ (L : ℝ) * Real.sqrt R * ‖z‖ := by
  have hw : ‖(fun i ↦ Real.sqrt ρ * z i : V → ℝ)‖ = Real.sqrt ρ * ‖z‖ := by
    have e : (fun i ↦ Real.sqrt ρ * z i : V → ℝ) = Real.sqrt ρ • z := by
      funext i; rfl
    rw [e, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 := hF.dist_le_mul (x + fun i ↦ Real.sqrt ρ * z i) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, hw] at h1
  have hsq : Real.sqrt ρ ≤ Real.sqrt R := Real.sqrt_le_sqrt hρ.2
  calc |F (x + fun i ↦ Real.sqrt ρ * z i) - F x|
      ≤ (L : ℝ) * (Real.sqrt ρ * ‖z‖) := h1
    _ ≤ (L : ℝ) * (Real.sqrt R * ‖z‖) := by gcongr
    _ = (L : ℝ) * Real.sqrt R * ‖z‖ := by ring

theorem integral_exp_pos {V : Type} [Fintype V]
    (hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V)) (c : ℝ) :
    0 < ∫ z, Real.exp (c * ‖z‖) ∂SpinGlass.standardGaussianVector V := by
  rw [integral_pos_iff_support_of_nonneg (by intro z; exact (Real.exp_pos _).le) (hExp c)]
  have hsupp : Function.support (fun z : V → ℝ ↦ Real.exp (c * ‖z‖)) = univ := by
    ext z; simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]
  exact zero_lt_one

theorem integrable_tilt_exp {V : Type} [Fintype V] {M a t : ℝ} {h : (V → ℝ) → ℝ}
    (hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V))
    (hM : 0 ≤ M) (ha : a ∈ Icc (0 : ℝ) 1) (hh : Continuous h) (hbd : ∀ z, |h z| ≤ M * ‖z‖)
    (ht : |t| ≤ 2) :
    Integrable (fun z ↦ Real.exp (t * a * h z)) (SpinGlass.standardGaussianVector V) := by
  refine Integrable.mono' (hExp (2 * M)) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_tilt_le hM (norm_nonneg z) ha ht (hbd z)

theorem continuousOn_tiltNum {V : Type} [Fintype V] {M a : ℝ} {h : (V → ℝ) → ℝ}
    (hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V))
    (hM : 0 ≤ M) (ha : a ∈ Icc (0 : ℝ) 1) (hh : Continuous h) (hbd : ∀ z, |h z| ≤ M * ‖z‖) :
    ContinuousOn (tiltNum V a h) (Icc 0 1) := by
  refine continuousOn_of_dominated (F := fun t z ↦ h z * Real.exp (t * a * h z))
    (bound := fun z ↦ M * Real.exp ((2 * M + 1) * ‖z‖)) ?_ ?_ ?_ ?_
  · intro t _
    exact Continuous.aestronglyMeasurable (f := fun z ↦ h z * Real.exp (t * a * h z))
      (by fun_prop)
  · intro t ht
    refine ae_of_all _ fun z => ?_
    exact norm_numer_le hM (norm_nonneg z) ha
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hbd z)
  · exact (hExp (2 * M + 1)).const_mul M
  · refine ae_of_all _ fun z => ?_
    exact (by fun_prop : Continuous fun t : ℝ ↦ h z * Real.exp (t * a * h z)).continuousOn

theorem hasDerivAt_tiltDen {V : Type} [Fintype V] {M a : ℝ} {h : (V → ℝ) → ℝ}
    (hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V))
    (hM : 0 ≤ M) (ha : a ∈ Icc (0 : ℝ) 1) (hh : Continuous h) (hbd : ∀ z, |h z| ≤ M * ‖z‖)
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (tiltDen V a h) (a * tiltNum V a h t0) t0 := by
  have hball : ∀ x ∈ Metric.ball t0 1, |x| ≤ 2 := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    exact abs_le.mpr ⟨by linarith [ht0.1, ht0.2], by linarith [ht0.1, ht0.2]⟩
  have ht0' : |t0| ≤ 2 := hball t0 (Metric.mem_ball_self one_pos)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := SpinGlass.standardGaussianVector V)
    (F := fun t z ↦ Real.exp (t * a * h z))
    (F' := fun t z ↦ a * (h z * Real.exp (t * a * h z)))
    (bound := fun z ↦ M * Real.exp ((2 * M + 1) * ‖z‖))
    (s := Metric.ball t0 1) (x₀ := t0)
    (Metric.ball_mem_nhds t0 one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2.congr_deriv ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    exact Continuous.aestronglyMeasurable (f := fun z ↦ Real.exp (t * a * h z)) (by fun_prop)
  · exact integrable_tilt_exp hExp hM ha hh hbd ht0'
  · exact Continuous.aestronglyMeasurable
      (f := fun z ↦ a * (h z * Real.exp (t0 * a * h z))) (by fun_prop)
  · refine ae_of_all _ fun z => ?_
    intro x hx
    exact norm_deriv_le hM (norm_nonneg z) ha (hball x hx) (hbd z)
  · exact (hExp (2 * M + 1)).const_mul M
  · refine ae_of_all _ fun z => ?_
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t * a * h z) (1 * a * h z) x :=
      ((hasDerivAt_id x).mul_const a).mul_const (h z)
    have h2 := h1.exp
    convert h2 using 1
    ring
  · simp only [tiltNum, integral_const_mul]

theorem lower_bound_tiltDen {V : Type} [Fintype V] {M a t : ℝ} {h : (V → ℝ) → ℝ}
    (hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V))
    (hM : 0 ≤ M) (ha : a ∈ Icc (0 : ℝ) 1) (hh : Continuous h) (hbd : ∀ z, |h z| ≤ M * ‖z‖)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ z, Real.exp (-M * ‖z‖) ∂SpinGlass.standardGaussianVector V ≤ tiltDen V a h t := by
  have ht2 : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha1 : |t * a| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht.1 ha.1)]
    nlinarith [ht.1, ht.2, ha.1, ha.2]
  refine integral_mono (hExp (-M)) (integrable_tilt_exp hExp hM ha hh hbd ht2) ?_
  intro z
  show Real.exp (-M * ‖z‖) ≤ Real.exp (t * a * h z)
  apply Real.exp_le_exp.mpr
  have hab : |t * a * h z| ≤ M * ‖z‖ := by
    rw [abs_mul]
    calc |t * a| * |h z| ≤ 1 * (M * ‖z‖) := mul_le_mul ha1 (hbd z) (abs_nonneg _) zero_le_one
      _ = M * ‖z‖ := one_mul _
  have := (abs_le.mp hab).1
  linarith

theorem tiltDen_zero_time {V : Type} [Fintype V] (a : ℝ) (h : (V → ℝ) → ℝ) :
    tiltDen V a h 0 = 1 := by
  simp [tiltDen]

theorem tilt_integral_eq_log {V : Type} [Fintype V] {M a : ℝ} {h : (V → ℝ) → ℝ}
    (hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V))
    (hM : 0 ≤ M) (ha : a ∈ Icc (0 : ℝ) 1) (ha0 : 0 < a) (hh : Continuous h)
    (hbd : ∀ z, |h z| ≤ M * ‖z‖) :
    ∫ t in Icc (0 : ℝ) 1, tiltNum V a h t / tiltDen V a h t
      = a⁻¹ * Real.log (tiltDen V a h 1) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, tiltDen V a h t ≠ 0 := fun t ht =>
    (lt_of_lt_of_le (integral_exp_pos hExp (-M)) (lower_bound_tiltDen hExp hM ha hh hbd ht)).ne'
  have hcont : ContinuousOn (tiltDen V a h) (Icc 0 1) := fun t ht =>
    (hasDerivAt_tiltDen hExp hM ha hh hbd ht).continuousAt.continuousWithinAt
  have hcontN := continuousOn_tiltNum hExp hM ha hh hbd
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.log (tiltDen V a h s)) (a * tiltNum V a h t / tiltDen V a h t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (hasDerivAt_tiltDen hExp hM ha hh hbd ht).log (hne t ht)
  have hcontF : ContinuousOn (fun t ↦ a * tiltNum V a h t / tiltDen V a h t) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.div (continuousOn_const.mul hcontN) hcont hne
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontF.intervalIntegrable
  simp only [mul_div_assoc, tiltDen_zero_time, Real.log_one, sub_zero] at hint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at hint
  rw [← hint, ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]

theorem integral_tilt_zero {V : Type} [Fintype V] {h : (V → ℝ) → ℝ} :
    ∫ t in Icc (0 : ℝ) 1, tiltNum V 0 h t / tiltDen V 0 h t
      = ∫ z, h z ∂SpinGlass.standardGaussianVector V := by
  have hN : ∀ t, tiltNum V 0 h t = ∫ z, h z ∂SpinGlass.standardGaussianVector V := by
    intro t; simp [tiltNum]
  have hD : ∀ t, tiltDen V 0 h t = 1 := by
    intro t; simp [tiltDen]
  simp only [hN, hD, div_one]
  simp

theorem main : SpinGlass.BP.GK.CenteredTiltIdentity := by
  intro hGEM V _ L R hR
  have hExp : ∀ c : ℝ, Integrable (fun z : V → ℝ ↦ Real.exp (c * ‖z‖))
      (SpinGlass.standardGaussianVector V) := fun c => hGEM V c
  set M : ℝ := (L : ℝ) * Real.sqrt R with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; positivity
  refine ⟨∫ z, Real.exp (-M * ‖z‖) ∂SpinGlass.standardGaussianVector V,
    integral_exp_pos hExp (-M), ?_⟩
  intro F hF ρ hρ a ha x
  have hFc : Continuous F := hF.continuous
  let h : (V → ℝ) → ℝ := fun z ↦ F (fun i ↦ x i + Real.sqrt ρ * z i) - F x
  have hh : Continuous h := by
    refine Continuous.sub ?_ continuous_const
    exact hFc.comp (continuous_pi fun i ↦ continuous_const.add
      (continuous_const.mul (continuous_apply i)))
  have hbd : ∀ z, |h z| ≤ M * ‖z‖ := fun z => abs_scaled_increment_le hF hρ x z
  intro G D N
  have hD : ∀ t, D t = tiltDen V a h t := fun t => by
    simp only [D, SpinGlass.gridHeat, Pi.zero_apply, zero_add]
    rfl
  have hN : ∀ t, N t = tiltNum V a h t := fun t => by
    simp only [N, SpinGlass.gridHeat, Pi.zero_apply, zero_add]
    rfl
  simp only [hD, hN]
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, tiltDen V a h t ≠ 0 := fun t ht =>
    (lt_of_lt_of_le (integral_exp_pos hExp (-M)) (lower_bound_tiltDen hExp hM ha hh hbd ht)).ne'
  have hcontD : ContinuousOn (tiltDen V a h) (Icc 0 1) := fun t ht =>
    (hasDerivAt_tiltDen hExp hM ha hh hbd ht).continuousAt.continuousWithinAt
  refine ⟨fun t ht => lower_bound_tiltDen hExp hM ha hh hbd ht, ?_, ?_⟩
  · exact (ContinuousOn.div (continuousOn_tiltNum hExp hM ha hh hbd) hcontD hne).integrableOn_Icc
  · unfold SpinGlass.BP.GK.heatTilt
    by_cases hpos : 0 < a
    · have hgh : SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * F y)) x
          = Real.exp (a * F x) * tiltDen V a h 1 := by
        unfold SpinGlass.gridHeat tiltDen
        rw [← integral_const_mul]
        congr 1
        funext z
        simp only [h]
        rw [← Real.exp_add]
        congr 1
        ring
      have hlog : Real.log (Real.exp (a * F x) * tiltDen V a h 1)
          = a * F x + Real.log (tiltDen V a h 1) := by
        rw [Real.log_mul (Real.exp_pos _).ne' (hne 1 ⟨zero_le_one, le_rfl⟩), Real.log_exp]
      simp only [hpos, ↓reduceIte, hgh, hlog, tilt_integral_eq_log hExp hM ha hpos hh hbd]
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    · have ha0 : a = 0 := le_antisymm (not_lt.mp hpos) ha.1
      subst ha0
      simp only [lt_irrefl, ↓reduceIte, integral_tilt_zero]
      have hnorm : Integrable (fun z : V → ℝ ↦ ‖z‖) (SpinGlass.standardGaussianVector V) :=
        Integrable.mono' (hExp 1) (continuous_norm.aestronglyMeasurable)
          (ae_of_all _ fun z => by
            show ‖‖z‖‖ ≤ Real.exp (1 * ‖z‖)
            rw [norm_norm, one_mul]
            linarith [Real.add_one_le_exp ‖z‖])
      have hint : Integrable h (SpinGlass.standardGaussianVector V) :=
        Integrable.mono' (hnorm.const_mul M) hh.aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbd z)
      have e : SpinGlass.gridHeat ρ F x = ∫ z, (h z + F x) ∂SpinGlass.standardGaussianVector V := by
        unfold SpinGlass.gridHeat
        congr 1
        funext z
        simp only [h]
        ring
      rw [e, integral_add hint (integrable_const _)]
      simp [add_comm]
