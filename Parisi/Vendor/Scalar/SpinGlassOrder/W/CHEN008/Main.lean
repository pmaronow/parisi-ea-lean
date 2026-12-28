-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.CHEN.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup
public import Parisi.Vendor.Scalar.SKMB.Paper.DoobHeat

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.CHEN008

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

private local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem measurable_sech : Measurable Paper.sech := by
  unfold Paper.sech
  exact measurable_const.div Real.continuous_cosh.measurable

private def sechFourth (x : ℝ) : ℝ := Paper.sech x ^ 4

private theorem sechFourth_nonneg (x : ℝ) : 0 ≤ sechFourth x :=
  pow_nonneg (Paper.sech_pos x).le _

private theorem sechFourth_le_one (x : ℝ) : sechFourth x ≤ 1 :=
  Paper.sech_fourth_le_one x

private theorem sechFourth_norm_le_one (x : ℝ) : ‖sechFourth x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sechFourth_nonneg x)]
  exact sechFourth_le_one x

private theorem measurable_sechFourth : Measurable sechFourth :=
  (measurable_sech.pow_const 4)

private theorem integrable_sechFourth_standardNormal (a s : ℝ) :
    Integrable (fun z : ℝ ↦ sechFourth (a + s * z)) standardNormal := by
  refine Integrable.of_bound
    ((measurable_sechFourth.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable)
    1 (ae_of_all _ fun z ↦ ?_)
  exact sechFourth_norm_le_one (a + s * z)

private theorem measurable_scalarGaussianHeat (f : ℝ → ℝ) (hf : Measurable f) (d : ℝ) :
    Measurable (scalarGaussianHeat f d) := by
  have h : Measurable (fun xz : ℝ × ℝ ↦ f (xz.1 + Real.sqrt d * xz.2)) :=
    hf.comp (measurable_fst.add (measurable_const.mul measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := standardNormal)).measurable

private theorem heat_eq_average {f : ℝ → ℝ} (hf : Measurable f)
    (w : ℝ) (hw : 0 ≤ w) (x : ℝ) :
    scalarGaussianHeat f w x = scalarGaussianAverage (Real.toNNReal w) f x := by
  unfold scalarGaussianHeat
  rw [scalarGaussianAverage_eq_standardNormal (Real.toNNReal w) hf x]
  congr 1
  funext z
  simp [Real.coe_toNNReal w hw]

private theorem heat_comp_add {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x, ‖f x‖ ≤ 1) (v d : ℝ) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    (∫ z, scalarGaussianHeat f d (Real.sqrt v * z) ∂standardNormal) =
      scalarGaussianHeat f (v + d) 0 := by
  let u := Real.toNNReal v
  let w := Real.toNNReal d
  have hu : (u : ℝ≥0) = Real.toNNReal v := rfl
  have hw : (w : ℝ≥0) = Real.toNNReal d := rfl
  have hsum : u + w = Real.toNNReal (v + d) := by
    apply NNReal.eq
    simp [u, w, Real.coe_toNNReal v hv, Real.coe_toNNReal d hd,
      Real.coe_toNNReal (v + d) (add_nonneg hv hd)]
  have hfInt : Integrable (fun y : ℝ ↦ f (0 + y))
      (gaussianReal 0 (u + w)) := by
    refine Integrable.of_bound
      ((hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      1 (ae_of_all _ fun y ↦ ?_)
    simpa only [Real.norm_eq_abs, zero_add] using hbound y
  have hAdd := scalarGaussianAverage_add u w f 0 hfInt
  have hfd : Measurable (scalarGaussianHeat f d) := measurable_scalarGaussianHeat f hf d
  calc
    _ = scalarGaussianHeat (fun x ↦ scalarGaussianHeat f d x) v 0 := by
      simp only [scalarGaussianHeat, zero_add]
    _ = scalarGaussianAverage u (scalarGaussianAverage w f) 0 := by
      rw [heat_eq_average hfd v hv 0]
      congr 1
      funext x
      exact heat_eq_average hf d hd x
    _ = scalarGaussianAverage (u + w) f 0 := hAdd
    _ = scalarGaussianHeat f (v + d) 0 := by
      rw [hsum]
      exact (heat_eq_average hf (v + d) (add_nonneg hv hd) 0).symm

private theorem sech_abs (x : ℝ) : Paper.sech |x| = Paper.sech x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Paper.sech_neg]

private theorem sechFourth_radial_antitone {x y : ℝ} (hxy : |x| ≤ |y|) :
    sechFourth y ≤ sechFourth x := by
  have h := Paper.sech_antitoneOn (abs_nonneg x) (abs_nonneg y) hxy
  rw [sech_abs y, sech_abs x] at h
  exact pow_le_pow_left₀ (Paper.sech_pos y).le h 4

theorem main : SpinGlass.BP.CHEN.CenteredDoobFourthMomentBound := by
  intro hCosh v d hv hd
  let f : ℝ → ℝ := sechFourth
  have hf : Measurable f := measurable_sechFourth
  have hbound : ∀ x, ‖f x‖ ≤ 1 := sechFourth_norm_le_one
  have hdoobMeas : Measurable (Paper.doobOperator (Real.toNNReal d) f) :=
    Paper.measurable_doobOperator _ f hf
  have hdoobBound (x : ℝ) : ‖Paper.doobOperator (Real.toNNReal d) f x‖ ≤ 1 :=
    Paper.norm_doobOperator_le _ f hf 1 hbound x
  have hheatMeas : Measurable (scalarGaussianHeat f d) :=
    measurable_scalarGaussianHeat f hf d
  have hheatBound (x : ℝ) : ‖scalarGaussianHeat f d x‖ ≤ 1 := by
    simpa [scalarGaussianHeat] using
      (norm_integral_le_of_norm_le_const (μ := standardNormal) (C := 1)
        (f := fun z ↦ f (x + Real.sqrt d * z))
        (Filter.Eventually.of_forall fun z ↦ hbound (x + Real.sqrt d * z)))
  have hdoobInt : Integrable
      (fun z : ℝ ↦ Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)) standardNormal := by
    refine Integrable.of_bound
      ((hdoobMeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      1 (ae_of_all _ fun z ↦ ?_)
    simpa only [Real.norm_eq_abs] using hdoobBound (Real.sqrt v * z)
  have hheatInt : Integrable
      (fun z : ℝ ↦ scalarGaussianHeat f d (Real.sqrt v * z)) standardNormal := by
    refine Integrable.of_bound
      ((hheatMeas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      1 (ae_of_all _ fun z ↦ ?_)
    simpa only [Real.norm_eq_abs] using hheatBound (Real.sqrt v * z)
  have hPoint (z : ℝ) :
      Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z) ≤
        scalarGaussianHeat f d (Real.sqrt v * z) := by
    change Paper.doobOperator (Real.toNNReal d) (fun y ↦ Paper.sech y ^ 4)
      (Real.sqrt v * z) ≤ scalarGaussianHeat (fun y ↦ Paper.sech y ^ 4) d (Real.sqrt v * z)
    exact hCosh d hd (Real.sqrt v * z)
  have hIntegral := integral_mono hdoobInt hheatInt hPoint
  have hCompose := heat_comp_add hf hbound v d hv hd
  have hRadialPoint (z : ℝ) :
      f (Real.sqrt (v + d) * z) ≤ f (Real.sqrt v * z) := by
    apply sechFourth_radial_antitone
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hroot : Real.sqrt v ≤ Real.sqrt (v + d) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right hd)
    exact mul_le_mul_of_nonneg_right hroot (abs_nonneg z)
  have hVdInt : Integrable (fun z : ℝ ↦ f (Real.sqrt (v + d) * z)) standardNormal :=
    by simpa [f] using integrable_sechFourth_standardNormal 0 (Real.sqrt (v + d))
  have hVInt : Integrable (fun z : ℝ ↦ f (Real.sqrt v * z)) standardNormal :=
    by simpa [f] using integrable_sechFourth_standardNormal 0 (Real.sqrt v)
  have hRadial := integral_mono hVdInt hVInt hRadialPoint
  change scalarGaussianHeat (fun x ↦ Paper.doobOperator (Real.toNNReal d)
      (fun y ↦ Paper.sech y ^ 4) x) v 0 ≤
    scalarGaussianHeat (fun y ↦ Paper.sech y ^ 4) v 0
  calc
    _ ≤ ∫ z, scalarGaussianHeat f d (Real.sqrt v * z) ∂standardNormal := by
      change (∫ z, Paper.doobOperator (Real.toNNReal d) f
        (0 + Real.sqrt v * z) ∂standardNormal) ≤ _
      simpa only [zero_add] using hIntegral
    _ = scalarGaussianHeat f (v + d) 0 := hCompose
    _ = ∫ z, f (Real.sqrt (v + d) * z) ∂standardNormal := by
      simp [scalarGaussianHeat]
    _ ≤ ∫ z, f (Real.sqrt v * z) ∂standardNormal := hRadial
    _ = scalarGaussianHeat f v 0 := by simp [scalarGaussianHeat]

end
end SpinGlass.W.CHEN008

end
