-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK002

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

instance standardNormal_isProbabilityMeasure : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

theorem standardNormal_map_sqrt_mul {r : ℝ} (hr : 0 ≤ r) :
    (SpinGlass.standardNormal).map (fun t : ℝ ↦ Real.sqrt r * t) = gaussianReal 0 r.toNNReal := by
  unfold SpinGlass.standardNormal
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  simp [Real.sq_sqrt hr, Real.coe_toNNReal _ hr]

theorem standardNormal_map_affine (x : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (SpinGlass.standardNormal).map (fun t : ℝ ↦ x + Real.sqrt c * t) =
      gaussianReal x c.toNNReal := by
  have hcomp : (fun t : ℝ ↦ x + Real.sqrt c * t) =
      (fun s : ℝ ↦ x + s) ∘ (fun t : ℝ ↦ Real.sqrt c * t) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_add x) (measurable_const_mul _),
    standardNormal_map_sqrt_mul hc, gaussianReal_map_const_add, zero_add]

theorem pair_map_affine (x : ℝ) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    ((SpinGlass.standardNormal).prod (SpinGlass.standardNormal)).map
        (fun p : ℝ × ℝ ↦ x + Real.sqrt ρ * p.1 + Real.sqrt σ * p.2) =
      gaussianReal x (ρ + σ).toNNReal := by
  have hcomp : (fun p : ℝ × ℝ ↦ x + Real.sqrt ρ * p.1 + Real.sqrt σ * p.2) =
      (fun s : ℝ ↦ x + s) ∘ (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun t : ℝ ↦ Real.sqrt ρ * t) (fun t : ℝ ↦ Real.sqrt σ * t) := by
    funext p
    simp [add_assoc]
  have hSum : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := by fun_prop
  have hProd : Measurable
      (Prod.map (fun t : ℝ ↦ Real.sqrt ρ * t) (fun t : ℝ ↦ Real.sqrt σ * t)) := by fun_prop
  have hShift : Measurable (fun s : ℝ ↦ x + s) := measurable_const_add x
  rw [hcomp, ← Measure.map_map hShift (hSum.comp hProd), ← Measure.map_map hSum hProd,
    ← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _),
    standardNormal_map_sqrt_mul hρ, standardNormal_map_sqrt_mul hσ]
  have hConv : ∀ μ ν : Measure ℝ, (μ.prod ν).map (fun q : ℝ × ℝ ↦ q.1 + q.2) = μ.conv ν :=
    fun _ _ ↦ rfl
  rw [hConv, gaussianReal_conv_gaussianReal, gaussianReal_map_const_add,
    ← Real.toNNReal_add hρ hσ]
  congr 1
  simp

theorem standardGaussianVector_map_affine (V : Type) [Fintype V] (c : ℝ) (hc : 0 ≤ c)
    (x : V → ℝ) :
    (SpinGlass.standardGaussianVector V).map (fun g : V → ℝ ↦ fun i ↦ x i + Real.sqrt c * g i) =
      Measure.pi fun i : V ↦ gaussianReal (x i) c.toNNReal := by
  unfold SpinGlass.standardGaussianVector
  have hmap : (Measure.pi fun _ : V ↦ SpinGlass.standardNormal).map
      (fun g : V → ℝ ↦ fun i ↦ x i + Real.sqrt c * g i) =
      Measure.pi fun i : V ↦ (SpinGlass.standardNormal).map (fun t : ℝ ↦ x i + Real.sqrt c * t) :=
    Measure.pi_map_pi (fun i ↦ ((measurable_const_add (x i)).comp
      (measurable_const_mul (Real.sqrt c))).aemeasurable)
  rw [hmap]
  congr 1
  funext i
  exact standardNormal_map_affine (x i) hc

theorem main : SpinGlass.BP.GK.GaussianTranslationConvolution := by
  intro V _ ρ σ hρ hσ x
  unfold SpinGlass.standardGaussianVector

  have he : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ V).symm
      ((Measure.pi fun _ : V ↦ SpinGlass.standardNormal).prod
        (Measure.pi fun _ : V ↦ SpinGlass.standardNormal))
      (Measure.pi fun _ : V ↦ (SpinGlass.standardNormal).prod SpinGlass.standardNormal) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ V (fun _ ↦ SpinGlass.standardNormal)
      (fun _ ↦ SpinGlass.standardNormal)).symm _
  have hPairPi : (Measure.pi fun _ : V ↦ (SpinGlass.standardNormal).prod
        SpinGlass.standardNormal).map
      (fun p : V → ℝ × ℝ ↦ fun i ↦ x i + Real.sqrt ρ * (p i).1 + Real.sqrt σ * (p i).2) =
      Measure.pi fun i : V ↦ gaussianReal (x i) (ρ + σ).toNNReal := by
    have hpi : (Measure.pi fun _ : V ↦ (SpinGlass.standardNormal).prod
        SpinGlass.standardNormal).map
        (fun p : V → ℝ × ℝ ↦ fun i ↦ x i + Real.sqrt ρ * (p i).1 + Real.sqrt σ * (p i).2) =
        Measure.pi fun i : V ↦
          (((SpinGlass.standardNormal).prod SpinGlass.standardNormal).map
            (fun q : ℝ × ℝ ↦ x i + Real.sqrt ρ * q.1 + Real.sqrt σ * q.2)) :=
      Measure.pi_map_pi (fun i ↦ (by fun_prop : Measurable
        (fun q : ℝ × ℝ ↦ x i + Real.sqrt ρ * q.1 + Real.sqrt σ * q.2)).aemeasurable)
    rw [hpi]
    congr 1
    funext i
    exact pair_map_affine (x i) hρ hσ
  have hF : (fun z : (V → ℝ) × (V → ℝ) ↦
      SpinGlass.BP.GK.fieldShift σ (SpinGlass.BP.GK.fieldShift ρ x z.1) z.2) =
      (fun p : V → ℝ × ℝ ↦ fun i ↦ x i + Real.sqrt ρ * (p i).1 + Real.sqrt σ * (p i).2) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ V).symm := by
    funext z
    funext i
    rfl
  have hG : Measurable (fun p : V → ℝ × ℝ ↦
      fun i ↦ x i + Real.sqrt ρ * (p i).1 + Real.sqrt σ * (p i).2) := by
    fun_prop
  have hR := standardGaussianVector_map_affine V (ρ + σ) (add_nonneg hρ hσ) x
  unfold SpinGlass.standardGaussianVector at hR
  rw [hF, ← Measure.map_map hG he.measurable, he.map_eq, hPairPi]
  exact hR.symm

end

end SpinGlass.W.GK002
