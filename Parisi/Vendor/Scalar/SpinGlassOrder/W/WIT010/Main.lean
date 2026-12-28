-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SKMB.Paper.DoobKernel
public import Parisi.Vendor.Scalar.SKMB.Paper.Hyperbolic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.WIT010

open MeasureTheory Set Filter ProbabilityTheory
open SpinGlass.BP.WIT

noncomputable section

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem continuous_tanh' : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr (fun x => (Paper.hasDerivAt_tanh x).continuousAt)

private theorem hasDerivAt_terminal (x : ℝ) : HasDerivAt terminal (Real.tanh x) x := by
  have h := ((Real.hasDerivAt_cosh x).const_mul 2).log (mul_pos two_pos (Real.cosh_pos x)).ne'
  have e : 2 * Real.sinh x / (2 * Real.cosh x) = Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [e] at h
  exact h

private theorem continuous_sech : Continuous Paper.sech := by
  unfold Paper.sech
  exact continuous_const.div Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')

private theorem abs_sech_sq_le (y : ℝ) : |Paper.sech y ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact Paper.sech_sq_le_one y

private theorem scalarGaussianHeat_affine (v : ℝ) (H : ℝ → ℝ)
    (hH : Integrable (fun z => H (Real.sqrt v * z)) standardNormal) :
    scalarGaussianHeat (fun x => 1 / 2 + H x * (1 / 2)) v 0 =
      1 / 2 + scalarGaussianHeat H v 0 * (1 / 2) := by
  unfold scalarGaussianHeat
  simp only [zero_add]
  rw [integral_add (integrable_const _) (hH.mul_const _), integral_const, integral_mul_const]
  simp

private theorem doob_terminal_drift (d : ℝ) (x : ℝ) :
    Paper.doobOperator (Real.toNNReal d)
        (fun y => Paper.sech y ^ 2 / 2 + Real.tanh y * Real.tanh y) x =
      1 / 2 + Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y ^ 2) x * (1 / 2) := by
  have hdrift : (fun y => Paper.sech y ^ 2 / 2 + Real.tanh y * Real.tanh y) =
      fun y => (fun _ => (1 / 2 : ℝ)) y + (fun y => Real.tanh y ^ 2 * (1 / 2 : ℝ)) y := by
    funext y
    have h := Paper.tanh_sq_add_sech_sq y
    simp only
    linear_combination h / 2
  have hmeas : Measurable (fun y => Real.tanh y ^ 2 * (1 / 2 : ℝ)) :=
    (((continuous_tanh'.pow 2).mul continuous_const).measurable)
  have hbound : ∀ y, ‖Real.tanh y ^ 2 * (1 / 2 : ℝ)‖ ≤ 1 := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [Paper.tanh_sq_add_sech_sq y, Paper.sech_sq_pos y]
  have hI1 : Integrable (fun y => Real.cosh y * (fun _ => (1 / 2 : ℝ)) y)
      (gaussianReal x (Real.toNNReal d)) :=
    (Paper.integrable_cosh_gaussianReal x _).mul_const _
  have hI2 : Integrable (fun y => Real.cosh y * (fun y => Real.tanh y ^ 2 * (1 / 2 : ℝ)) y)
      (gaussianReal x (Real.toNNReal d)) :=
    Paper.integrable_cosh_mul_gaussianReal x _ _ hmeas 1 hbound
  have hsplit := Paper.doobOperator_add_of_integrable (Real.toNNReal d) x
    (fun _ => (1 / 2 : ℝ)) (fun y => Real.tanh y ^ 2 * (1 / 2 : ℝ)) hI1 hI2
  rw [hdrift]
  refine hsplit.trans ?_
  rw [Paper.doobOperator_const, Paper.doobOperator_mul_const]

private theorem rightTiltResponse_deriv (v : ℝ) (d : ℝ)
    (hint : Integrable (fun z => Paper.doobOperator (Real.toNNReal d)
      (fun y => Real.tanh y ^ 2) (Real.sqrt v * z)) standardNormal)
    (hderiv : HasDerivWithinAt (fun u => averagedDoob v u terminal)
      (averagedDoob v d (fun y => Paper.sech y ^ 2 / 2 + Real.tanh y * Real.tanh y))
      (Ici 0) d) :
    HasDerivWithinAt (rightTiltResponse v) (rightSecondMoment v d / 2) (Ici 0) d := by
  have hresp : averagedDoob v d (fun y => Paper.sech y ^ 2 / 2 + Real.tanh y * Real.tanh y) =
      1 / 2 + rightSecondMoment v d * (1 / 2) := by
    unfold averagedDoob rightSecondMoment
    have hfun : Paper.doobOperator (Real.toNNReal d)
        (fun y => Paper.sech y ^ 2 / 2 + Real.tanh y * Real.tanh y) =
        fun x => 1 / 2 + Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y ^ 2) x * (1 / 2) :=
      funext (doob_terminal_drift d)
    rw [hfun, scalarGaussianHeat_affine v (fun x => Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y ^ 2) x) hint]
    rfl
  have hD : HasDerivWithinAt (fun u => averagedDoob v u terminal -
      scalarGaussianHeat terminal v 0 - u / 2)
      (1 / 2 + rightSecondMoment v d * (1 / 2) - 1 / 2) (Ici 0) d := by
    rw [← hresp]
    exact (hderiv.sub_const _).sub ((hasDerivWithinAt_id d (Ici 0)).div_const 2)
  have hfun : rightTiltResponse v = fun u => averagedDoob v u terminal -
      scalarGaussianHeat terminal v 0 - u / 2 := rfl
  rw [hfun]
  convert hD using 1
  ring

private theorem rightSecondMoment_deriv (v : ℝ)
    (hderiv : HasDerivWithinAt (fun u => averagedDoob v u (fun x => Real.tanh x ^ 2))
      (averagedDoob v 0 (fun y => (2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2) / 2
        + Real.tanh y * (2 * Real.tanh y * Paper.sech y ^ 2))) (Ici 0) 0) :
    HasDerivWithinAt (rightSecondMoment v)
      (scalarGaussianHeat (fun x => (Real.cosh x)⁻¹ ^ 4) v 0) (Ici 0) 0 := by
  have hfun : Paper.doobOperator (Real.toNNReal 0)
      (fun y => (2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2) / 2
        + Real.tanh y * (2 * Real.tanh y * Paper.sech y ^ 2)) =
      fun x => (Real.cosh x)⁻¹ ^ 4 := by
    funext x
    rw [Real.toNNReal_zero, Paper.doobOperator_zero]
    simp only [Paper.sech, one_div]
    ring
  have hg : averagedDoob v 0 (fun y => (2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2) / 2
        + Real.tanh y * (2 * Real.tanh y * Paper.sech y ^ 2)) =
      scalarGaussianHeat (fun x => (Real.cosh x)⁻¹ ^ 4) v 0 := by
    unfold averagedDoob
    rw [hfun]
  rw [← hg]
  exact hderiv

theorem main : SpinGlass.BP.WIT.RightCellDerivatives := by
  intro hShifts hHeat hGen v hv

  have hT : ∀ x : ℝ, HasDerivAt Real.tanh (Paper.sech x ^ 2) x :=
    fun x => Paper.hasDerivAt_tanh x
  have hcontT : Continuous (fun y : ℝ => Paper.sech y ^ 2) := by
    have := continuous_sech
    fun_prop
  have hterm : ∀ d : ℝ, 0 ≤ d →
      HasDerivWithinAt (fun u => averagedDoob v u terminal)
        (averagedDoob v d (fun y => Paper.sech y ^ 2 / 2 + Real.tanh y * Real.tanh y))
        (Ici 0) d := fun d hd =>
    (hGen hShifts hHeat terminal Real.tanh (fun y => Paper.sech y ^ 2) 1 1
      hasDerivAt_terminal hT hcontT (fun y => (Real.abs_tanh_lt_one y).le)
      (fun y => abs_sech_sq_le y) v d hv hd).2

  have hf₁ : ∀ x : ℝ, HasDerivAt (fun y => Real.tanh y ^ 2) (2 * Real.tanh x * Paper.sech x ^ 2) x := by
    intro x
    convert (Paper.hasDerivAt_tanh x).pow 2 using 1
    norm_num
  have hf₂ : ∀ x : ℝ, HasDerivAt (fun y => 2 * Real.tanh y * Paper.sech y ^ 2)
      (2 * Paper.sech x ^ 4 - 4 * Real.tanh x ^ 2 * Paper.sech x ^ 2) x := by
    intro x
    convert ((Paper.hasDerivAt_tanh x).const_mul 2).mul (Paper.hasDerivAt_sech_sq x) using 1
    ring
  have hcontF₂ : Continuous (fun y : ℝ =>
      2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2) := by
    have := continuous_sech
    have := continuous_tanh'
    fun_prop
  have hbF₁ : ∀ y : ℝ, |2 * Real.tanh y * Paper.sech y ^ 2| ≤ 2 := by
    intro y
    have ht1 := Real.neg_one_lt_tanh y
    have ht2 := Real.tanh_lt_one y
    have hs0 := Paper.sech_sq_pos y
    have hs1 : Paper.sech y ^ 2 ≤ 1 := Paper.sech_sq_le_one y
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.tanh y) hs0.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Real.tanh y) hs0.le]
  have hbF₂ : ∀ y : ℝ, |2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2| ≤ 6 := by
    intro y
    have ht2 : Real.tanh y ^ 2 ≤ 1 := by
      nlinarith [Paper.tanh_sq_add_sech_sq y, Paper.sech_sq_pos y]
    have hs0 := Paper.sech_sq_pos y
    have hs1 : Paper.sech y ^ 2 ≤ 1 := Paper.sech_sq_le_one y
    have hs4 : Paper.sech y ^ 4 ≤ 1 := by
      have : Paper.sech y ^ 4 = (Paper.sech y ^ 2) ^ 2 := by ring
      rw [this]
      nlinarith
    have hp0 : 0 ≤ Real.tanh y ^ 2 * Paper.sech y ^ 2 := mul_nonneg (sq_nonneg _) hs0.le
    have hp1 : Real.tanh y ^ 2 * Paper.sech y ^ 2 ≤ 1 := by nlinarith
    have hq0 : 0 ≤ Paper.sech y ^ 4 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have hsq : ∀ d : ℝ, 0 ≤ d →
      Integrable (fun z => Paper.doobOperator (Real.toNNReal d)
        (fun y => Real.tanh y ^ 2) (Real.sqrt v * z)) standardNormal ∧
      HasDerivWithinAt (fun u => averagedDoob v u (fun x => Real.tanh x ^ 2))
        (averagedDoob v d (fun y => (2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2) / 2
          + Real.tanh y * (2 * Real.tanh y * Paper.sech y ^ 2))) (Ici 0) d := fun d hd =>
    hGen hShifts hHeat (fun x => Real.tanh x ^ 2) (fun y => 2 * Real.tanh y * Paper.sech y ^ 2)
      (fun y => 2 * Paper.sech y ^ 4 - 4 * Real.tanh y ^ 2 * Paper.sech y ^ 2) 2 6
      hf₁ hf₂ hcontF₂ hbF₁ hbF₂ v d hv hd
  refine ⟨fun d hd => rightTiltResponse_deriv v d (hsq d hd).1 (hterm d hd), ?_⟩
  exact rightSecondMoment_deriv v (hsq 0 le_rfl).2

end

end SpinGlass.W.WIT010
