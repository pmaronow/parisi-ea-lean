-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements

@[expose] public section

namespace SpinGlass.W.WIT012

open MeasureTheory Set

theorem main : SpinGlass.BP.WIT.StabilityIntegralOnWindow := by
  intro t γ ht hγ hpos q
  have : IsProbabilityMeasure standardNormal := by
    unfold standardNormal; infer_instance
  have hr : 0 < Real.sqrt (γ + t) := Real.sqrt_pos.mpr hpos
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := q.2.1
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hsr : Real.sqrt (γ + t * (q : ℝ)) ≤ Real.sqrt (γ + t) := by
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_left hq1 ht
    linarith
  have hs0 : 0 ≤ Real.sqrt (γ + t * (q : ℝ)) := Real.sqrt_nonneg _
  have hc0 : 0 < (Real.cosh 1)⁻¹ := inv_pos.mpr (Real.cosh_pos 1)
  set s : ℝ := Real.sqrt (γ + t * (q : ℝ)) with hs_def
  set r : ℝ := Real.sqrt (γ + t) with hr_def
  set W : Set ℝ := Icc (-(1 / r)) (1 / r) with hW_def
  have hWmeas : MeasurableSet W := measurableSet_Icc

  have hpt : ∀ z ∈ W, (Real.cosh 1)⁻¹ ^ 4 ≤ (Real.cosh (s * z))⁻¹ ^ 4 := by
    intro z hz
    have hz' : |z| ≤ 1 / r := abs_le.mpr hz
    have habs : |s * z| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs0]
      calc s * |z| ≤ r * (1 / r) := mul_le_mul hsr hz' (abs_nonneg _) hr.le
        _ = 1 := by field_simp
    have hcosh : Real.cosh (s * z) ≤ Real.cosh 1 := by
      apply Real.cosh_le_cosh.mpr
      simpa using habs
    have hinv : (Real.cosh 1)⁻¹ ≤ (Real.cosh (s * z))⁻¹ :=
      inv_anti₀ (Real.cosh_pos _) hcosh
    exact pow_le_pow_left₀ hc0.le hinv 4

  have hcont : Continuous fun z : ℝ => (Real.cosh (s * z))⁻¹ ^ 4 := by
    have hcosh_cont : Continuous fun z : ℝ => Real.cosh (s * z) :=
      Real.continuous_cosh.comp (continuous_const.mul continuous_id)
    have hne : ∀ z : ℝ, Real.cosh (s * z) ≠ 0 := fun z => (Real.cosh_pos _).ne'
    exact (hcosh_cont.inv₀ hne).pow 4
  have hbound : ∀ z : ℝ, 0 ≤ (Real.cosh (s * z))⁻¹ ^ 4 ∧ (Real.cosh (s * z))⁻¹ ^ 4 ≤ 1 := by
    intro z
    have h1 : 1 ≤ Real.cosh (s * z) := Real.one_le_cosh _
    have hpos' : 0 < (Real.cosh (s * z))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
    have hle : (Real.cosh (s * z))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    exact ⟨by positivity, pow_le_one₀ hpos'.le hle⟩
  have hint_g : Integrable (fun z : ℝ => (Real.cosh (s * z))⁻¹ ^ 4) standardNormal :=
    Integrable.mono' (integrable_const (1 : ℝ)) hcont.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (hbound z).1]
        exact (hbound z).2)
  have hint_f : Integrable (W.indicator fun _ : ℝ => (Real.cosh 1)⁻¹ ^ 4) standardNormal :=
    (integrable_const _).indicator hWmeas

  have hmono : ∫ z, W.indicator (fun _ : ℝ => (Real.cosh 1)⁻¹ ^ 4) z ∂standardNormal ≤
      ∫ z, (Real.cosh (s * z))⁻¹ ^ 4 ∂standardNormal := by
    apply integral_mono hint_f hint_g
    intro z
    by_cases hz : z ∈ W
    · rw [indicator_of_mem hz]
      exact hpt z hz
    · rw [indicator_of_notMem hz]
      exact (hbound z).1
  rw [integral_indicator_const _ hWmeas, smul_eq_mul, mul_comm] at hmono
  unfold pointMassStabilityIntegral
  simpa only [hs_def, mul_comm] using hmono
