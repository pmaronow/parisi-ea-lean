-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Spin.SpinGlassOrder.Model
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

theorem hasDerivAt_standardNormalDensity (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have hquad : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x := by
    convert (hasDerivAt_pow 2 x).neg.div_const (2 : ℝ) using 1
    norm_num
    ring
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  convert hquad.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

private theorem integrable_standardNormal_iff_density {f : ℝ → ℝ} :
    Integrable f standardNormal ↔ Integrable (fun x ↦ gaussianPDFReal 0 1 x * f x) volume := by
  rw [standardNormal, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ (fun _ ↦ gaussianPDF_lt_top)) (g := f) (μ := volume))

theorem standardNormal_integral_mul_eq_integral_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hfi : Integrable f standardNormal)
    (hxf : Integrable (fun x ↦ x * f x) standardNormal)
    (hdf : Integrable (deriv f) standardNormal) :
    (∫ x, x * f x ∂standardNormal) = ∫ x, deriv f x ∂standardNormal := by
  let p := gaussianPDFReal 0 1
  have hprod : (fun x ↦ (-x * p x) * f x) = fun x ↦ -(p x * (x * f x)) := by
    ext x
    ring
  have hIp : Integrable ((fun x ↦ -x * p x) * f) volume := by
    change Integrable (fun x ↦ (-x * p x) * f x) volume
    rw [hprod]
    exact (integrable_standardNormal_iff_density.1 hxf).neg
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := p) (u' := fun x ↦ -x * p x) (v := f) (v' := deriv f)
    (fun x _ ↦ hasDerivAt_standardNormalDensity x) (fun x _ ↦ (hf x).hasDerivAt)
    (integrable_standardNormal_iff_density.1 hdf)
    hIp
    (integrable_standardNormal_iff_density.1 hfi)
  rw [standardNormal, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  rw [hprod, integral_neg, neg_neg] at hparts
  exact hparts.symm

private theorem integrable_standardNormal_abs :
    Integrable (fun z : ℝ ↦ |z|) standardNormal := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  simpa only [Real.norm_eq_abs, id_eq, standardNormal] using h.norm

theorem standardNormal_hasDerivAt_amplitude {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hdf : Continuous (deriv f)) (hC : ∀ y, |deriv f y| ≤ C)
    (a s : ℝ) (hint : Integrable (fun z ↦ f (a + s * z)) standardNormal) :
    Integrable (fun z ↦ z * deriv f (a + s * z)) standardNormal ∧
    HasDerivAt (fun u ↦ ∫ z, f (a + u * z) ∂standardNormal)
      (∫ z, z * deriv f (a + s * z) ∂standardNormal) s := by
  have hfc : Continuous f := hf.continuous
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := fun u z ↦ f (a + u * z)) (F' := fun u z ↦ z * deriv f (a + u * z))
    (bound := fun z ↦ |z| * C) univ_mem
  · exact Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)
  · exact hint
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun z u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  · exact integrable_standardNormal_abs.mul_const C
  · exact ae_of_all _ fun z u _ ↦ by
      have harg : HasDerivAt (fun r : ℝ ↦ a + r * z) z u := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id u).mul_const z).const_add a
      have hcomp := (hf (a + u * z)).hasDerivAt.scomp u (h := fun r ↦ a + r * z) harg
      simpa only [Function.comp_def, smul_eq_mul] using hcomp

private theorem integrable_standardNormal_of_bounded_deriv {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hC : ∀ y, |deriv f y| ≤ C) (a s : ℝ) :
    Integrable (fun z ↦ f (a + s * z)) standardNormal := by
  have hfc := hf.continuous
  have hbound : Integrable (fun z ↦ |f a| + |z| * (C * |s|)) standardNormal :=
    (integrable_const _).add (integrable_standardNormal_abs.mul_const _)
  apply hbound.mono' (Continuous.aestronglyMeasurable (by fun_prop))
  exact ae_of_all _ fun z ↦ by
    have hinc := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun x _ ↦ hf x) (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hC x)
      convex_univ (mem_univ a) (mem_univ (a + s * z))
    simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul] at hinc
    rw [Real.norm_eq_abs]
    have htriangle := abs_add_le (f (a + s * z) - f a) (f a)
    rw [sub_add_cancel] at htriangle
    linarith

def scalarGaussianHeat (f : ℝ → ℝ) (v a : ℝ) : ℝ :=
  ∫ z, f (a + Real.sqrt v * z) ∂standardNormal

theorem scalarGaussianHeat_zero (f : ℝ → ℝ) (a : ℝ) : scalarGaussianHeat f 0 a = f a := by
  simp [scalarGaussianHeat, standardNormal]

theorem hasDerivAt_scalarGaussianHeat_variance_pos {f : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f))
    (hddf : Continuous (deriv (deriv f)))
    (h₁ : ∀ y, |deriv f y| ≤ C₁) (h₂ : ∀ y, |deriv (deriv f) y| ≤ C₂)
    (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u ↦ scalarGaussianHeat f u a)
      (scalarGaussianHeat (deriv (deriv f)) v a / 2) v := by
  let g (z : ℝ) := deriv f (a + Real.sqrt v * z)
  have hdg (z : ℝ) : HasDerivAt g (Real.sqrt v * deriv (deriv f) (a + Real.sqrt v * z)) z := by
    have harg : HasDerivAt (fun y : ℝ ↦ a + Real.sqrt v * y) (Real.sqrt v) z := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul (Real.sqrt v)).const_add a
    have hcomp := (hdf (a + Real.sqrt v * z)).hasDerivAt.scomp z
      (h := fun y ↦ a + Real.sqrt v * y) harg
    simpa only [Function.comp_def, smul_eq_mul] using hcomp
  have hderiv : deriv g = fun z ↦ Real.sqrt v * deriv (deriv f) (a + Real.sqrt v * z) :=
    funext fun z ↦ (hdg z).deriv
  have hdg_diff : Differentiable ℝ g := fun z ↦ (hdg z).differentiableAt
  have hg : Integrable g standardNormal := by
    apply Integrable.of_bound hdg_diff.continuous.aestronglyMeasurable C₁
    exact ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs, g] using h₁ (a + Real.sqrt v * z)
  have hg' : Integrable (deriv g) standardNormal := by
    rw [hderiv]
    apply Integrable.const_mul _
    apply Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) C₂
    exact ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using h₂ (a + Real.sqrt v * z)
  have hamp := standardNormal_hasDerivAt_amplitude hf hdf.continuous h₁ a (Real.sqrt v)
    (integrable_standardNormal_of_bounded_deriv hf h₁ a (Real.sqrt v))
  have hibp := standardNormal_integral_mul_eq_integral_deriv hdg_diff hg hamp.1 hg'
  have hrepr : (∫ z, z * g z ∂standardNormal) =
      Real.sqrt v * scalarGaussianHeat (deriv (deriv f)) v a := by
    rw [hibp, hderiv, integral_const_mul]
    rfl
  have hcoef : (1 / (2 * Real.sqrt v)) * (∫ z, z * g z ∂standardNormal) =
      scalarGaussianHeat (deriv (deriv f)) v a / 2 := by
    rw [hrepr]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hv)]
  have hcomp := hamp.2.scomp v (h := Real.sqrt) (Real.hasDerivAt_sqrt hv.ne')
  change HasDerivAt ((fun u ↦ ∫ z, f (a + u * z) ∂standardNormal) ∘ Real.sqrt)
    ((1 / (2 * Real.sqrt v)) * (∫ z, z * g z ∂standardNormal)) v at hcomp
  simpa only [Function.comp_def, hcoef, scalarGaussianHeat] using hcomp

theorem hasDerivWithinAt_scalarGaussianHeat_variance {f : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f))
    (hddf : Continuous (deriv (deriv f)))
    (h₁ : ∀ y, |deriv f y| ≤ C₁) (h₂ : ∀ y, |deriv (deriv f) y| ≤ C₂)
    (a : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (fun u ↦ scalarGaussianHeat f u a)
      (scalarGaussianHeat (deriv (deriv f)) v a / 2) (Ici 0) v := by
  have hpos {s : ℝ} (hs : 0 < s) :=
    hasDerivAt_scalarGaussianHeat_variance_pos hf hdf hddf h₁ h₂ a hs
  rcases eq_or_lt_of_le hv with rfl | hv'
  · have hamp := standardNormal_hasDerivAt_amplitude hf hdf.continuous h₁ a 0
      (integrable_standardNormal_of_bounded_deriv hf h₁ a 0)
    have hcontin : ContinuousAt (fun u ↦ scalarGaussianHeat f u a) 0 := by
      have hsqrt : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
      simpa only [Real.sqrt_zero, scalarGaussianHeat, Function.comp_def] using
        (hamp.2.continuousAt.comp_of_eq hsqrt Real.sqrt_zero)
    have hgc : ContinuousAt (fun u ↦ scalarGaussianHeat (deriv (deriv f)) u a) 0 := by
      unfold scalarGaussianHeat
      exact continuousAt_of_dominated (μ := standardNormal) (bound := fun _ ↦ C₂)
        (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun u ↦ ae_of_all _ fun z ↦ by
          simpa only [Real.norm_eq_abs] using h₂ (a + Real.sqrt u * z)) (integrable_const _)
        (ae_of_all _ fun _ ↦ by fun_prop)
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun u hu ↦ (hpos hu).differentiableAt.differentiableWithinAt)
      hcontin.continuousWithinAt self_mem_nhdsWithin ?_
    have hlim := (hgc.div_const 2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with u hu
    exact (hpos hu).deriv.symm
  · exact (hpos hv').hasDerivWithinAt

end

end SpinGlass
