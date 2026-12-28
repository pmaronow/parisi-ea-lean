-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GS.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GS036

open MeasureTheory Set SpinGlass.BP.GS
open scoped Interval

lemma triangle_integral (q δ : ℝ) :
    (∫ r in q..(q + δ), (q + δ - r)) = δ ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

theorem main : SpinGlass.BP.GS.ForwardCurvatureFromArea := by
  intro S q δ rate hδ hrate hrd hS0 hcont hbound hint
  have hle : q ≤ q + δ := by linarith
  have hmem : ∀ r ∈ Icc q (q + δ), q ≤ r ∧ r ≤ q + δ := fun r hr => hr

  have hlow : ∀ r ∈ Icc q (q + δ), Real.exp (-2) * S q ≤ S r := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := hmem r hr
    have hsmall : 2 * rate * (r - q) ≤ 2 := by
      have h1 : rate * (r - q) ≤ rate * δ :=
        mul_le_mul_of_nonneg_left (by linarith) hrate
      nlinarith
    have hexp : Real.exp (-2) ≤ Real.exp (-(2 * rate * (r - q))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hSq : 0 ≤ S q := hS0
    calc Real.exp (-2) * S q ≤ Real.exp (-(2 * rate * (r - q))) * S q :=
          mul_le_mul_of_nonneg_right hexp hSq
      _ ≤ S r := hbound r hr

  have hcont' : ContinuousOn (fun r ↦ (q + δ - r) * S r) (uIcc q (q + δ)) := by
    rw [uIcc_of_le hle]
    exact ((continuousOn_const.sub continuousOn_id).mul hcont)
  have hint' : IntervalIntegrable (fun r ↦ (q + δ - r) * S r) MeasureTheory.volume q (q + δ) :=
    hcont'.intervalIntegrable
  have hconst : IntervalIntegrable (fun r ↦ Real.exp (-2) * S q * (q + δ - r))
      MeasureTheory.volume q (q + δ) := by
    apply Continuous.intervalIntegrable
    fun_prop

  have hmono : (∫ r in q..(q + δ), Real.exp (-2) * S q * (q + δ - r)) ≤
      ∫ r in q..(q + δ), (q + δ - r) * S r := by
    apply intervalIntegral.integral_mono_on hle hconst hint'
    intro r hr
    have hw : 0 ≤ q + δ - r := by linarith [hr.2]
    have := mul_le_mul_of_nonneg_right (hlow r hr) hw
    linarith [this]
  have hscale : (∫ r in q..(q + δ), Real.exp (-2) * S q * (q + δ - r)) =
      Real.exp (-2) * S q * (δ ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, triangle_integral]
  rw [hscale] at hmono
  have hA : Real.exp (-2) * S q * (δ ^ 2 / 2) ≤ δ ^ 2 := hmono.trans hint

  have hpos : 0 < δ ^ 2 / 2 := by positivity
  have hE : 0 < Real.exp 2 := Real.exp_pos 2
  have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have hB : S q * (δ ^ 2 / 2) ≤ Real.exp 2 * (δ ^ 2 / 2) * 2 := by
    have h2 : S q * (δ ^ 2 / 2) = Real.exp 2 * (Real.exp (-2) * S q * (δ ^ 2 / 2)) := by
      rw [hinv]
      field_simp
    rw [h2]
    have h3 : Real.exp 2 * (Real.exp (-2) * S q * (δ ^ 2 / 2)) ≤ Real.exp 2 * δ ^ 2 :=
      mul_le_mul_of_nonneg_left hA hE.le
    nlinarith [h3]
  have hfinal : S q ≤ 2 * Real.exp 2 := by
    have := (mul_le_mul_iff_of_pos_right hpos).mp (by linarith [hB] : S q * (δ ^ 2 / 2) ≤
      (2 * Real.exp 2) * (δ ^ 2 / 2))
    exact this
  exact hfinal

end SpinGlass.W.GS036

end
