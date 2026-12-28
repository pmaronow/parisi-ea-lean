-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus
public import Parisi.Vendor.Scalar.SKMB.Paper.Hyperbolic

@[expose] public section

namespace SpinGlass.W.WIT003

open MeasureTheory Set

noncomputable section

private theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x => (Paper.hasDerivAt_tanh x).continuousAt

private theorem hasDerivAt_terminal (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (2 * Real.cosh y)) (Real.tanh x) x := by
  have hc : 2 * Real.cosh x ≠ 0 := by
    have := Real.cosh_pos x
    positivity
  have h := ((Real.hasDerivAt_cosh x).const_mul 2).log hc
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp

private theorem deriv_terminal :
    deriv (fun y : ℝ => Real.log (2 * Real.cosh y)) = Real.tanh :=
  funext fun x => (hasDerivAt_terminal x).deriv

private theorem deriv_deriv_terminal :
    deriv (deriv (fun y : ℝ => Real.log (2 * Real.cosh y))) = fun x => 1 - Real.tanh x ^ 2 := by
  rw [deriv_terminal]
  funext x
  have h := Paper.tanh_sq_add_sech_sq x
  have hd := (Paper.hasDerivAt_tanh x).deriv
  rw [hd]
  linarith

private theorem differentiable_terminal :
    Differentiable ℝ (fun y : ℝ => Real.log (2 * Real.cosh y)) :=
  fun x => (hasDerivAt_terminal x).differentiableAt

private theorem differentiable_deriv_terminal :
    Differentiable ℝ (deriv (fun y : ℝ => Real.log (2 * Real.cosh y))) := by
  rw [deriv_terminal]
  exact fun x => (Paper.hasDerivAt_tanh x).differentiableAt

private theorem continuous_deriv_deriv_terminal :
    Continuous (deriv (deriv (fun y : ℝ => Real.log (2 * Real.cosh y)))) := by
  rw [deriv_deriv_terminal]
  exact continuous_const.sub (continuous_tanh.pow 2)

private theorem abs_deriv_terminal_le (y : ℝ) :
    |deriv (fun y : ℝ => Real.log (2 * Real.cosh y)) y| ≤ 1 := by
  rw [deriv_terminal, abs_le]
  constructor
  · exact (abs_lt.1 (Real.abs_tanh_lt_one y)).1.le
  · exact (abs_lt.1 (Real.abs_tanh_lt_one y)).2.le

private theorem abs_deriv_deriv_terminal_le (y : ℝ) :
    |deriv (deriv (fun y : ℝ => Real.log (2 * Real.cosh y))) y| ≤ 1 := by
  rw [deriv_deriv_terminal]
  have h := abs_lt.1 (Real.abs_tanh_lt_one y)
  have hsq : Real.tanh y ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Real.tanh y)]

private theorem heat_deriv_deriv_terminal (v : ℝ) :
    scalarGaussianHeat (deriv (deriv (fun y : ℝ => Real.log (2 * Real.cosh y)))) v 0 =
      1 - SpinGlass.BP.WIT.tanhSquareAverage v := by
  have : IsProbabilityMeasure standardNormal := by unfold standardNormal; infer_instance
  rw [deriv_deriv_terminal]
  unfold scalarGaussianHeat
  have hint : Integrable (fun z : ℝ => Real.tanh (Real.sqrt v * z) ^ 2) standardNormal := by
    refine Integrable.of_bound
      (((continuous_tanh.pow 2).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      1 ?_
    refine ae_of_all _ fun z => ?_
    have h := abs_lt.1 (Real.abs_tanh_lt_one (Real.sqrt v * z))
    have hsq : Real.tanh (Real.sqrt v * z) ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq
  simp only [zero_add]
  rw [integral_sub (integrable_const 1) hint, integral_const]
  simp [SpinGlass.BP.WIT.tanhSquareAverage, scalarGaussianHeat]

theorem main : SpinGlass.BP.WIT.DiracTrialDerivative := by
  intro t γ ht hγ q hq
  have hv : 0 < γ + t * q := add_pos_of_pos_of_nonneg hγ (mul_nonneg ht.le hq.1)
  have hH := SpinGlass.hasDerivAt_scalarGaussianHeat_variance_pos
    differentiable_terminal differentiable_deriv_terminal continuous_deriv_deriv_terminal
    abs_deriv_terminal_le abs_deriv_deriv_terminal_le 0 hv
  rw [heat_deriv_deriv_terminal] at hH
  have hL : HasDerivAt (fun u : ℝ => γ + t * u) t q := by
    simpa using ((hasDerivAt_id q).const_mul t).const_add γ
  have hcomp := hH.comp q hL
  have hP : HasDerivAt (fun u : ℝ => t * (1 - u) ^ 2 / 4) (t * (-(2 * (1 - q))) / 4) q := by
    have h := (((((hasDerivAt_id q).const_sub 1).pow 2).const_mul t).div_const 4)
    convert h using 1
    · simp
    · simp
  have key := hcomp.add hP
  exact key.congr_deriv (by
    simp only [SpinGlass.BP.WIT.tanhSquareAverage]
    ring)

end

end SpinGlass.W.WIT003
