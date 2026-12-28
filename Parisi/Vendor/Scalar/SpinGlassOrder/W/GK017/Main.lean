-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK017

open MeasureTheory ProbabilityTheory

instance standardNormal_isProbabilityMeasure' : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

instance standardGaussianVector_isProbabilityMeasure (V : Type) [Fintype V] :
    IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

theorem continuous_fieldShift {V : Type} [Fintype V] (ρ : ℝ) (x : V → ℝ) :
    Continuous (fun z : V → ℝ ↦ SpinGlass.BP.GK.fieldShift ρ x z) := by
  unfold SpinGlass.BP.GK.fieldShift
  fun_prop

theorem lip_growth {V : Type} [Fintype V] (F : (V → ℝ) → ℝ) (L : NNReal)
    (hF : LipschitzWith L F) (x : V → ℝ) (ρ : ℝ) (z : V → ℝ) :
    |F (SpinGlass.BP.GK.fieldShift ρ x z)| ≤
      (|F 0| + L * ‖x‖) + L * Real.sqrt ρ * ‖z‖ := by
  have h1 : dist (F (SpinGlass.BP.GK.fieldShift ρ x z)) (F 0) ≤
      L * dist (SpinGlass.BP.GK.fieldShift ρ x z) 0 := hF.dist_le_mul _ _
  have h1' : |F (SpinGlass.BP.GK.fieldShift ρ x z) - F 0| ≤
      L * ‖SpinGlass.BP.GK.fieldShift ρ x z‖ := by
    rw [← Real.dist_eq, ← dist_zero_right]
    simpa [dist_zero_right] using h1
  have h2 : ‖SpinGlass.BP.GK.fieldShift ρ x z‖ ≤ ‖x‖ + Real.sqrt ρ * ‖z‖ := by
    have hs : SpinGlass.BP.GK.fieldShift ρ x z = x + Real.sqrt ρ • z := by
      funext i
      simp [SpinGlass.BP.GK.fieldShift, smul_eq_mul]
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ρ)]
  have hL : (0 : ℝ) ≤ (L : ℝ) := L.2
  have h3 : (L : ℝ) * ‖SpinGlass.BP.GK.fieldShift ρ x z‖ ≤
      (L : ℝ) * (‖x‖ + Real.sqrt ρ * ‖z‖) := mul_le_mul_of_nonneg_left h2 hL
  have h4 := abs_add_le (F 0) (F (SpinGlass.BP.GK.fieldShift ρ x z) - F 0)
  rw [add_sub_cancel] at h4
  calc |F (SpinGlass.BP.GK.fieldShift ρ x z)|
      ≤ |F 0| + |F (SpinGlass.BP.GK.fieldShift ρ x z) - F 0| := h4
    _ ≤ |F 0| + (L : ℝ) * (‖x‖ + Real.sqrt ρ * ‖z‖) := by linarith
    _ = (|F 0| + L * ‖x‖) + L * Real.sqrt ρ * ‖z‖ := by ring

theorem integrable_exp_lip (hE : SpinGlass.BP.GK.GaussianExponentialMoment)
    {V : Type} [Fintype V] (F : (V → ℝ) → ℝ) (L : NNReal) (hF : LipschitzWith L F)
    (x : V → ℝ) (ρ c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun z : V → ℝ ↦ Real.exp (c * F (SpinGlass.BP.GK.fieldShift ρ x z)))
      (SpinGlass.standardGaussianVector V) := by
  have hE' : ∀ (A : ℝ), Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖))
      (SpinGlass.standardGaussianVector V) := fun A ↦ hE V A
  have hint := (hE' (c * (L * Real.sqrt ρ))).const_mul (Real.exp (c * (|F 0| + L * ‖x‖)))
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact (Real.continuous_exp.comp (continuous_const.mul
      (hF.continuous.comp (continuous_fieldShift ρ x)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hg := lip_growth F L hF x ρ z
    calc c * F (SpinGlass.BP.GK.fieldShift ρ x z)
        ≤ c * |F (SpinGlass.BP.GK.fieldShift ρ x z)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hc
      _ ≤ c * ((|F 0| + L * ‖x‖) + L * Real.sqrt ρ * ‖z‖) :=
          mul_le_mul_of_nonneg_left hg hc
      _ = c * (|F 0| + L * ‖x‖) + c * (L * Real.sqrt ρ) * ‖z‖ := by ring

theorem integrable_lip (hE : SpinGlass.BP.GK.GaussianExponentialMoment)
    {V : Type} [Fintype V] (F : (V → ℝ) → ℝ) (L : NNReal) (hF : LipschitzWith L F)
    (x : V → ℝ) (ρ : ℝ) :
    Integrable (fun z : V → ℝ ↦ F (SpinGlass.BP.GK.fieldShift ρ x z))
      (SpinGlass.standardGaussianVector V) := by
  have hE' : ∀ (A : ℝ), Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖))
      (SpinGlass.standardGaussianVector V) := fun A ↦ hE V A
  have hM0 : 0 ≤ |F 0| + L * ‖x‖ := by positivity
  have hB : 0 ≤ (L : ℝ) * Real.sqrt ρ := mul_nonneg L.2 (Real.sqrt_nonneg ρ)
  have hint := (hE' 1).const_mul ((|F 0| + L * ‖x‖) + L * Real.sqrt ρ)
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact (hF.continuous.comp (continuous_fieldShift ρ x)).aestronglyMeasurable
  · have hg := lip_growth F L hF x ρ z
    have ht : 0 ≤ ‖z‖ := norm_nonneg z
    have he : 1 + ‖z‖ ≤ Real.exp (1 * ‖z‖) := by
      rw [one_mul]; linarith [Real.add_one_le_exp ‖z‖]
    have hpoly : (|F 0| + L * ‖x‖) + L * Real.sqrt ρ * ‖z‖ ≤
        ((|F 0| + L * ‖x‖) + L * Real.sqrt ρ) * (1 + ‖z‖) := by
      nlinarith [mul_nonneg hM0 ht, mul_nonneg hB ht]
    have hfin := mul_le_mul_of_nonneg_left he (add_nonneg hM0 hB)
    rw [Real.norm_eq_abs]
    exact le_trans hg (hpoly.trans hfin)

theorem integral_exp_lip_pos (hE : SpinGlass.BP.GK.GaussianExponentialMoment)
    {V : Type} [Fintype V] (F : (V → ℝ) → ℝ) (L : NNReal) (hF : LipschitzWith L F)
    (x : V → ℝ) (ρ c : ℝ) (hc : 0 ≤ c) :
    0 < ∫ z, Real.exp (c * F (SpinGlass.BP.GK.fieldShift ρ x z))
      ∂(SpinGlass.standardGaussianVector V) := by
  have hi := integrable_exp_lip hE F L hF x ρ c hc
  rw [integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) hi]
  have hsupp : Function.support
      (fun z : V → ℝ ↦ Real.exp (c * F (SpinGlass.BP.GK.fieldShift ρ x z))) = Set.univ := by
    ext z
    simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]
  norm_num

theorem main : SpinGlass.BP.GK.HeatTiltContraction := by
  intro hE V _ a ρ K ha hK F G L M hF hG hFG x
  unfold SpinGlass.BP.GK.heatTilt
  rcases ha.eq_or_lt with h0 | hpos
  ·
    subst h0
    simp only [lt_self_iff_false, ite_false]
    have hFi := integrable_lip hE F L hF x ρ
    have hGi := integrable_lip hE G M hG x ρ
    have key : SpinGlass.gridHeat ρ F x - SpinGlass.gridHeat ρ G x =
        ∫ z, (F (SpinGlass.BP.GK.fieldShift ρ x z) - G (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) := by
      show (∫ z, F (SpinGlass.BP.GK.fieldShift ρ x z) ∂(SpinGlass.standardGaussianVector V)) -
        (∫ z, G (SpinGlass.BP.GK.fieldShift ρ x z) ∂(SpinGlass.standardGaussianVector V)) = _
      exact (integral_sub hFi hGi).symm
    rw [key]
    have hb := norm_integral_le_of_norm_le_const (μ := SpinGlass.standardGaussianVector V)
      (C := K)
      (f := fun z ↦ F (SpinGlass.BP.GK.fieldShift ρ x z) - G (SpinGlass.BP.GK.fieldShift ρ x z))
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]
        exact hFG _)
    rw [Real.norm_eq_abs] at hb
    simpa using hb
  ·
    simp only [hpos, ite_true]
    have hu : SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * F y)) x =
        ∫ z, Real.exp (a * F (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) := rfl
    have hv : SpinGlass.gridHeat ρ (fun y ↦ Real.exp (a * G y)) x =
        ∫ z, Real.exp (a * G (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) := rfl
    rw [hu, hv]
    have hFi := integrable_exp_lip hE F L hF x ρ a ha
    have hGi := integrable_exp_lip hE G M hG x ρ a ha
    have hFi' := hFi.const_mul (Real.exp (a * K))
    have hGi' := hGi.const_mul (Real.exp (a * K))
    have hu_pos := integral_exp_lip_pos hE F L hF x ρ a ha
    have hv_pos := integral_exp_lip_pos hE G M hG x ρ a ha

    have pw1 : ∀ z : V → ℝ,
        Real.exp (a * F (SpinGlass.BP.GK.fieldShift ρ x z)) ≤
          Real.exp (a * K) * Real.exp (a * G (SpinGlass.BP.GK.fieldShift ρ x z)) := by
      intro z
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h' := mul_le_mul_of_nonneg_left (abs_le.mp (hFG (SpinGlass.BP.GK.fieldShift ρ x z))).2 ha
      rw [mul_sub] at h'
      linarith
    have pw2 : ∀ z : V → ℝ,
        Real.exp (a * G (SpinGlass.BP.GK.fieldShift ρ x z)) ≤
          Real.exp (a * K) * Real.exp (a * F (SpinGlass.BP.GK.fieldShift ρ x z)) := by
      intro z
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h' := mul_le_mul_of_nonneg_left
        (abs_le.mp (hFG (SpinGlass.BP.GK.fieldShift ρ x z))).1 ha
      have e1 : a * (F (SpinGlass.BP.GK.fieldShift ρ x z) - G (SpinGlass.BP.GK.fieldShift ρ x z)) =
          a * F (SpinGlass.BP.GK.fieldShift ρ x z) - a * G (SpinGlass.BP.GK.fieldShift ρ x z) :=
        mul_sub _ _ _
      have e2 : a * -K = -(a * K) := mul_neg _ _
      linarith
    have hle1 : ∫ z, Real.exp (a * F (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) ≤
        Real.exp (a * K) * ∫ z, Real.exp (a * G (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) := by
      rw [← integral_const_mul]
      exact integral_mono hFi hGi' (fun z ↦ pw1 z)
    have hle2 : ∫ z, Real.exp (a * G (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) ≤
        Real.exp (a * K) * ∫ z, Real.exp (a * F (SpinGlass.BP.GK.fieldShift ρ x z))
          ∂(SpinGlass.standardGaussianVector V) := by
      rw [← integral_const_mul]
      exact integral_mono hGi hFi' (fun z ↦ pw2 z)
    set u := ∫ z, Real.exp (a * F (SpinGlass.BP.GK.fieldShift ρ x z))
      ∂(SpinGlass.standardGaussianVector V) with hu_def
    set v := ∫ z, Real.exp (a * G (SpinGlass.BP.GK.fieldShift ρ x z))
      ∂(SpinGlass.standardGaussianVector V) with hv_def
    have hlog1 : Real.log u ≤ a * K + Real.log v := by
      calc Real.log u ≤ Real.log (Real.exp (a * K) * v) := Real.log_le_log hu_pos hle1
        _ = a * K + Real.log v := by
          rw [Real.log_mul (Real.exp_pos _).ne' hv_pos.ne', Real.log_exp]
    have hlog2 : Real.log v ≤ a * K + Real.log u := by
      calc Real.log v ≤ Real.log (Real.exp (a * K) * u) := Real.log_le_log hv_pos hle2
        _ = a * K + Real.log u := by
          rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end SpinGlass.W.GK017
