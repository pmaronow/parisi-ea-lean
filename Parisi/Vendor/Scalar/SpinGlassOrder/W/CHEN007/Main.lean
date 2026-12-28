-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.W.WIT005.Main

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN007

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

private theorem opposite_reciprocal_fourth {u a : ℝ} (hu : 0 < u) (ha : 0 < a) :
    (u - a) * (u⁻¹ ^ 4 - a⁻¹ ^ 4) ≤ 0 := by
  rcases le_total u a with hua | hau
  · have hinv : a⁻¹ ≤ u⁻¹ := by
      simpa [one_div] using (one_div_le_one_div_of_le hu hua)
    have hpow : a⁻¹ ^ 4 ≤ u⁻¹ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hua)
      (sub_nonneg.mpr hpow)
  · have hinv : u⁻¹ ≤ a⁻¹ := by
      simpa [one_div] using (one_div_le_one_div_of_le ha hau)
    have hpow : u⁻¹ ^ 4 ≤ a⁻¹ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hinv 4
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hau)
      (sub_nonpos.mpr hpow)

theorem main : SpinGlass.BP.CHEN.CoshTiltFourthMomentBound := by
  intro d hd x
  let v : ℝ≥0 := d.toNNReal
  let f : ℝ → ℝ := fun y ↦ Paper.sech y ^ 4
  let a : ℝ := ∫ y, Real.cosh y ∂gaussianReal x v
  let g : ℝ → ℝ := fun y ↦ (Real.cosh y - a) * (f y - a⁻¹ ^ 4)
  change Paper.doobOperator v f x ≤ scalarGaussianHeat f d x

  have hv : (v : ℝ) = d := by
    dsimp [v]
    exact Real.coe_toNNReal d hd
  have hf_meas : Measurable f := by
    dsimp [f, Paper.sech]
    fun_prop
  have hf_bound (y : ℝ) : ‖f y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Paper.sech_pos y).le _)]
    exact Paper.sech_fourth_le_one y

  have hcosh_int : Integrable Real.cosh (gaussianReal x v) :=
    Paper.integrable_cosh_gaussianReal x v
  have hf_int : Integrable f (gaussianReal x v) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hf_bound)
  have hcf_int : Integrable (fun y ↦ Real.cosh y * f y) (gaussianReal x v) :=
    Paper.integrable_cosh_mul_gaussianReal x v f hf_meas 1 hf_bound

  have ha_pos : 0 < a := by
    dsimp [a]
    rw [Paper.integral_cosh_gaussianReal]
    positivity

  have hpoint (y : ℝ) : g y ≤ 0 := by
    have h := opposite_reciprocal_fourth (Real.cosh_pos y) ha_pos
    simpa [g, f, Paper.sech] using h

  have hcosh_scale : Integrable (fun y ↦ Real.cosh y * (a⁻¹ ^ 4))
      (gaussianReal x v) := hcosh_int.mul_const _
  have hf_scale : Integrable (fun y ↦ a * f y) (gaussianReal x v) :=
    hf_int.const_mul _
  have hconst : Integrable (fun _ : ℝ ↦ a * a⁻¹ ^ 4) (gaussianReal x v) :=
    integrable_const _
  have hexpand : g = fun y ↦
      (Real.cosh y * f y - Real.cosh y * (a⁻¹ ^ 4)) - a * f y + a * a⁻¹ ^ 4 := by
    funext y
    dsimp [g]
    ring
  have hg_int : Integrable g (gaussianReal x v) := by
    rw [hexpand]
    exact ((hcf_int.sub hcosh_scale).sub hf_scale).add hconst

  have hcov_int : (∫ y, g y ∂gaussianReal x v) ≤ 0 :=
    integral_nonpos (fun y ↦ hpoint y)

  have hexpect :
      (∫ y, g y ∂gaussianReal x v) =
        (∫ y, Real.cosh y * f y ∂gaussianReal x v) -
          a⁻¹ ^ 4 * a - a * (∫ y, f y ∂gaussianReal x v) + a * a⁻¹ ^ 4 := by
    calc
      (∫ y, g y ∂gaussianReal x v) =
          ∫ y, ((Real.cosh y * f y - Real.cosh y * (a⁻¹ ^ 4)) - a * f y) +
            (a * a⁻¹ ^ 4) ∂gaussianReal x v := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun y ↦ by rw [hexpand]
      _ = (∫ y, (Real.cosh y * f y - Real.cosh y * (a⁻¹ ^ 4)) - a * f y
            ∂gaussianReal x v) +
          (∫ y, a * a⁻¹ ^ 4 ∂gaussianReal x v) :=
            integral_add ((hcf_int.sub hcosh_scale).sub hf_scale) hconst
      _ = (∫ y, Real.cosh y * f y - Real.cosh y * (a⁻¹ ^ 4)
            ∂gaussianReal x v) -
          (∫ y, a * f y ∂gaussianReal x v) +
          (∫ y, a * a⁻¹ ^ 4 ∂gaussianReal x v) := by
            exact congrArg (fun z ↦ z + (∫ y, a * a⁻¹ ^ 4 ∂gaussianReal x v))
              (integral_sub (hcf_int.sub hcosh_scale) hf_scale)
      _ = ((∫ y, Real.cosh y * f y ∂gaussianReal x v) -
            (∫ y, Real.cosh y * (a⁻¹ ^ 4) ∂gaussianReal x v)) -
          (∫ y, a * f y ∂gaussianReal x v) +
          (∫ y, a * a⁻¹ ^ 4 ∂gaussianReal x v) := by
            exact congrArg (fun z ↦ z - (∫ y, a * f y ∂gaussianReal x v) +
                (∫ y, a * a⁻¹ ^ 4 ∂gaussianReal x v))
              (integral_sub hcf_int hcosh_scale)
      _ = (∫ y, Real.cosh y * f y ∂gaussianReal x v) -
          a⁻¹ ^ 4 * a - a * (∫ y, f y ∂gaussianReal x v) + a * a⁻¹ ^ 4 := by
            rw [integral_mul_const, integral_const_mul, integral_const]
            simp [a]
            ring

  have hweighted :
      (∫ y, Real.cosh y * f y ∂gaussianReal x v) ≤
        a * (∫ y, f y ∂gaussianReal x v) := by
    rw [hexpect] at hcov_int
    nlinarith [hcov_int]

  have hnormalizer : a = Real.exp ((v : ℝ) / 2) * Real.cosh x := by
    dsimp [a]
    exact Paper.integral_cosh_gaussianReal x v
  have hdoob : Paper.doobOperator v f x ≤ ∫ y, f y ∂gaussianReal x v := by
    unfold Paper.doobOperator
    calc
      Real.exp (-(v : ℝ) / 2) / Real.cosh x *
          (∫ y, Real.cosh y * f y ∂gaussianReal x v) ≤
        Real.exp (-(v : ℝ) / 2) / Real.cosh x *
          (a * (∫ y, f y ∂gaussianReal x v)) :=
            mul_le_mul_of_nonneg_left hweighted
              (div_nonneg (Real.exp_pos _).le (Real.cosh_pos x).le)
      _ = ∫ y, f y ∂gaussianReal x v := by
        rw [hnormalizer]
        have hx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
        field_simp [hx]
        rw [← Real.exp_add]
        simp

  have hheat : scalarGaussianHeat f d x = ∫ y, f y ∂gaussianReal x v := by
    unfold scalarGaussianHeat
    rw [standardNormal]
    rw [← hv]
    exact (SpinGlass.W.WIT005.integral_gaussianReal_eq_affine x v f hf_meas).symm
  rw [hheat]
  exact hdoob

end

end SpinGlass.W.CHEN007

end
