-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SKMB.Lemmas.SpinGlass.GaussianIntegrationByParts
public import Parisi.Vendor.Scalar.SKMB.Common.Mathlib.Probability.Distributions.Gaussian.ExpGrowth

@[expose] public section

namespace SpinGlass.W.WIT007

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

theorem integral_exp_mul_gaussianReal_eq {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) (v : NNReal) :
    ∫ y, Real.exp (a * y) * f y ∂(gaussianReal x v) =
      Real.exp (a * x + (v : ℝ) * a ^ 2 / 2) *
        SpinGlass.scalarGaussianHeat f (v : ℝ) (x + (v : ℝ) * a) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var, SpinGlass.scalarGaussianHeat_zero]
  · have hv' : v ≠ 0 := hv
    have hmap : gaussianReal x v = (gaussianReal 0 v).map (fun w => w + x) := by
      rw [gaussianReal_map_add_const, zero_add]
    have hG : Continuous (fun y => Real.exp (a * y) * f y) :=
      (by fun_prop : Continuous fun y => Real.exp (a * y)).mul hf
    have hshift : ∫ y, Real.exp (a * y) * f y ∂(gaussianReal x v) =
        ∫ w, Real.exp (a * (w + x)) * f (w + x) ∂(gaussianReal 0 v) := by
      rw [hmap, integral_map (measurable_add_const x).aemeasurable hG.aestronglyMeasurable]
    have hpoint : ∀ w : ℝ, Real.exp (a * (w + x)) * f (w + x) =
        Real.exp (a * x) * (Real.exp (a * w) * f (x + w)) := by
      intro w
      rw [add_comm w x, show a * (x + w) = a * x + a * w by ring, Real.exp_add]
      ring
    have hfactor : ∀ w : ℝ, Real.exp (a * w) * f (x + w) =
        Real.exp ((v : ℝ) * a ^ 2 / 2) * (f (x + w) * Real.exp (a * w - (v : ℝ) * a ^ 2 / 2)) := by
      intro w
      have hew : Real.exp (a * w) =
          Real.exp (a * w - (v : ℝ) * a ^ 2 / 2) * Real.exp ((v : ℝ) * a ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hew]
      ring
    have htilt : ∫ w, f (x + w) * Real.exp (a * w - (v : ℝ) * a ^ 2 / 2) ∂(gaussianReal 0 v) =
        ∫ w, f (x + (w + (v : ℝ) * a)) ∂(gaussianReal 0 v) :=
      gaussianTilt_eq_shift (F := fun w => f (x + w)) hv' a
    have hexp : ∫ w, Real.exp (a * w) * f (x + w) ∂(gaussianReal 0 v) =
        Real.exp ((v : ℝ) * a ^ 2 / 2) *
          ∫ w, f (x + (w + (v : ℝ) * a)) ∂(gaussianReal 0 v) := by
      simp_rw [hfactor]
      rw [integral_const_mul, htilt]
    have hheat : SpinGlass.scalarGaussianHeat f (v : ℝ) (x + (v : ℝ) * a) =
        ∫ w, f (x + (w + (v : ℝ) * a)) ∂(gaussianReal 0 v) := by
      have h := SpinGlass.scalarGaussianAverage_eq_standardNormal v hf.measurable
        (x + (v : ℝ) * a)
      simp only [SpinGlass.scalarGaussianAverage] at h
      unfold SpinGlass.scalarGaussianHeat
      rw [← h]
      congr 1
      funext w
      congr 1
      ring
    rw [hshift]
    simp_rw [hpoint]
    rw [integral_const_mul, hexp, hheat, Real.exp_add]
    ring

theorem integrable_exp_mul_of_linearGrowth {g : ℝ → ℝ} (hg : Continuous g)
    (hlin : SKMB.SpinGlass.HasLinearGrowth g) {a : ℝ} (ha : |a| ≤ 1) (x : ℝ) (v : NNReal) :
    Integrable (fun y => Real.exp (a * y) * g y) (gaussianReal x v) := by
  obtain ⟨C, D, hC, hD, hb⟩ := hlin
  have hmeas : AEStronglyMeasurable (fun y => Real.exp (a * y) * g y) (gaussianReal x v) :=
    ((by fun_prop : Continuous fun y => Real.exp (a * y)).mul hg).aestronglyMeasurable
  have hexp_le : ∀ y : ℝ, Real.exp (a * y) ≤ Real.exp |y| := by
    intro y
    apply Real.exp_le_exp.2
    calc a * y ≤ |a * y| := le_abs_self _
      _ = |a| * |y| := abs_mul _ _
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ = |y| := one_mul _
  have hg_le : ∀ y : ℝ, |g y| ≤ (C + D) * Real.exp |y| := by
    intro y
    have h1 : C + D * |y| ≤ (C + D) * (|y| + 1) := by
      nlinarith [abs_nonneg y]
    have h2 : (C + D) * (|y| + 1) ≤ (C + D) * Real.exp |y| :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp |y|) (by linarith)
    exact (hb y).trans (h1.trans h2)
  refine ((ColeHopfFoundation.ProbabilityTheory.integrable_exp_mul_abs_gaussianReal x v 2).const_mul
    (C + D)).mono' hmeas
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    show 2 * |y| = |y| + |y| by ring, Real.exp_add]
  calc Real.exp (a * y) * |g y| ≤ Real.exp |y| * ((C + D) * Real.exp |y|) :=
        mul_le_mul (hexp_le y) (hg_le y) (abs_nonneg _) (Real.exp_pos _).le
    _ = (C + D) * (Real.exp |y| * Real.exp |y|) := by ring

theorem doobOperator_cosh_split {f : ℝ → ℝ} (hf : Continuous f)
    (hlin : SKMB.SpinGlass.HasLinearGrowth f) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    Paper.doobOperator (Real.toNNReal d) f x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f d (x + d) +
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f d (x - d) := by
  have hv : ((Real.toNNReal d : NNReal) : ℝ) = d := Real.coe_toNNReal d hd
  have hint1 := integrable_exp_mul_of_linearGrowth hf hlin (a := 1) (by norm_num) x
    (Real.toNNReal d)
  have hint2 := integrable_exp_mul_of_linearGrowth hf hlin (a := -1) (by norm_num) x
    (Real.toNNReal d)
  have hsplit : ∫ y, Real.cosh y * f y ∂(gaussianReal x (Real.toNNReal d)) =
      (∫ y, Real.exp (1 * y) * f y ∂(gaussianReal x (Real.toNNReal d)) +
        ∫ y, Real.exp (-1 * y) * f y ∂(gaussianReal x (Real.toNNReal d))) / 2 := by
    rw [← integral_add hint1 hint2, ← integral_div]
    congr 1
    funext y
    rw [Real.cosh_eq]
    simp only [one_mul, neg_one_mul]
    ring
  unfold Paper.doobOperator
  rw [hsplit, integral_exp_mul_gaussianReal_eq hf 1 x _,
    integral_exp_mul_gaussianReal_eq hf (-1) x _, hv]
  unfold SpinGlass.BP.WIT.coshWeight
  have e1 : x + d * 1 = x + d := by ring
  have e2 : x + d * (-1) = x - d := by ring
  have e3 : 1 * x + d * 1 ^ 2 / 2 = x + d / 2 := by ring
  have e4 : -1 * x + d * (-1) ^ 2 / 2 = -x + d / 2 := by ring
  rw [e1, e2, e3, e4]
  have k1 : Real.exp (-d / 2) * Real.exp (x + d / 2) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have k2 : Real.exp (-d / 2) * Real.exp (-x + d / 2) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [one_mul, neg_one_mul]
  linear_combination (SpinGlass.scalarGaussianHeat f d (x + d) /
      (2 * Real.cosh x)) * k1 +
    (SpinGlass.scalarGaussianHeat f d (x - d) / (2 * Real.cosh x)) * k2

theorem doobOperator_sinh_split {f : ℝ → ℝ} (hf : Continuous f)
    (hlin : SKMB.SpinGlass.HasLinearGrowth f) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y * f y) x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f d (x + d) -
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f d (x - d) := by
  have hv : ((Real.toNNReal d : NNReal) : ℝ) = d := Real.coe_toNNReal d hd
  have hint1 := integrable_exp_mul_of_linearGrowth hf hlin (a := 1) (by norm_num) x
    (Real.toNNReal d)
  have hint2 := integrable_exp_mul_of_linearGrowth hf hlin (a := -1) (by norm_num) x
    (Real.toNNReal d)
  have hsplit : ∫ y, Real.cosh y * (Real.tanh y * f y) ∂(gaussianReal x (Real.toNNReal d)) =
      (∫ y, Real.exp (1 * y) * f y ∂(gaussianReal x (Real.toNNReal d)) -
        ∫ y, Real.exp (-1 * y) * f y ∂(gaussianReal x (Real.toNNReal d))) / 2 := by
    rw [← integral_sub hint1 hint2, ← integral_div]
    congr 1
    funext y
    have hct : Real.cosh y * Real.tanh y = Real.sinh y := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos y).ne']
    calc Real.cosh y * (Real.tanh y * f y) = (Real.cosh y * Real.tanh y) * f y := by ring
      _ = Real.sinh y * f y := by rw [hct]
      _ = (Real.exp (1 * y) * f y - Real.exp (-1 * y) * f y) / 2 := by
        rw [Real.sinh_eq]
        simp only [one_mul, neg_one_mul]
        ring
  unfold Paper.doobOperator
  rw [hsplit, integral_exp_mul_gaussianReal_eq hf 1 x _,
    integral_exp_mul_gaussianReal_eq hf (-1) x _, hv]
  unfold SpinGlass.BP.WIT.coshWeight
  have e1 : x + d * 1 = x + d := by ring
  have e2 : x + d * (-1) = x - d := by ring
  have e3 : 1 * x + d * 1 ^ 2 / 2 = x + d / 2 := by ring
  have e4 : -1 * x + d * (-1) ^ 2 / 2 = -x + d / 2 := by ring
  rw [e1, e2, e3, e4]
  have k1 : Real.exp (-d / 2) * Real.exp (x + d / 2) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have k2 : Real.exp (-d / 2) * Real.exp (-x + d / 2) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [one_mul, neg_one_mul]
  linear_combination (SpinGlass.scalarGaussianHeat f d (x + d) /
      (2 * Real.cosh x)) * k1 -
    (SpinGlass.scalarGaussianHeat f d (x - d) / (2 * Real.cosh x)) * k2

theorem main : SpinGlass.BP.WIT.CoshHeatShifts := by
  unfold SpinGlass.BP.WIT.CoshHeatShifts
  intro f hf hlin d x hd
  exact ⟨doobOperator_cosh_split hf hlin hd x, doobOperator_sinh_split hf hlin hd x⟩

end

end SpinGlass.W.WIT007

end
