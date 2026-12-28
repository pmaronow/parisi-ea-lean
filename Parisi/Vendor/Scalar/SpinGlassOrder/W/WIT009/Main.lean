-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SKMB.Paper.DoobHeat

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace SpinGlass.W.WIT009

open MeasureTheory ProbabilityTheory Set Filter Topology

private instance instIsProbabilityStandardNormal :
    IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

private theorem integrable_abs_standardNormal :
    Integrable (fun z : ℝ => |z|) SpinGlass.standardNormal := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  simpa only [Real.norm_eq_abs, id_eq, SpinGlass.standardNormal] using h.norm

private lemma coshWeight_nonneg' (a x : ℝ) : 0 ≤ SpinGlass.BP.WIT.coshWeight a x :=
  div_nonneg (Real.exp_pos _).le (by linarith [Real.cosh_pos x])

private lemma coshWeight_one_le (x : ℝ) : SpinGlass.BP.WIT.coshWeight 1 x ≤ 1 := by
  unfold SpinGlass.BP.WIT.coshWeight
  rw [div_le_one (by linarith [Real.cosh_pos x]), one_mul, Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

private lemma coshWeight_neg_one_le (x : ℝ) : SpinGlass.BP.WIT.coshWeight (-1) x ≤ 1 := by
  unfold SpinGlass.BP.WIT.coshWeight
  rw [div_le_one (by linarith [Real.cosh_pos x]), neg_one_mul, Real.cosh_eq]
  linarith [Real.exp_pos x]

private lemma coshWeight_sum (x : ℝ) :
    SpinGlass.BP.WIT.coshWeight 1 x + SpinGlass.BP.WIT.coshWeight (-1) x = 1 := by
  unfold SpinGlass.BP.WIT.coshWeight
  rw [← add_div, one_mul, neg_one_mul,
    div_eq_one_iff_eq (mul_pos two_pos (Real.cosh_pos x)).ne', Real.cosh_eq]
  ring

private lemma abs_heat_le_const {p : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |p y| ≤ M) (v c : ℝ) :
    |SpinGlass.scalarGaussianHeat p v c| ≤ M := by
  have h := norm_integral_le_of_norm_le_const (μ := SpinGlass.standardNormal)
    (f := fun z : ℝ => p (c + Real.sqrt v * z)) (C := M)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _)
  rw [probReal_univ, mul_one] at h
  simpa only [Real.norm_eq_abs, SpinGlass.scalarGaussianHeat] using h

private lemma integrable_heat {p : ℝ → ℝ} (hp : Continuous p) {M : ℝ} (hM : ∀ y, |p y| ≤ M)
    (v c : ℝ) : Integrable (fun z : ℝ => p (c + Real.sqrt v * z)) SpinGlass.standardNormal :=
  Integrable.of_bound
    (hp.comp (show Continuous fun z : ℝ => c + Real.sqrt v * z by fun_prop)).aestronglyMeasurable
    M (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _)

private lemma heat_add_bdd {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) {Mp Mq : ℝ}
    (hMp : ∀ y, |p y| ≤ Mp) (hMq : ∀ y, |q y| ≤ Mq) (v c : ℝ) :
    SpinGlass.scalarGaussianHeat (fun y => p y + q y) v c =
      SpinGlass.scalarGaussianHeat p v c + SpinGlass.scalarGaussianHeat q v c :=
  integral_add (integrable_heat hp hMp v c) (integrable_heat hq hMq v c)

private lemma heat_sub_bdd {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) {Mp Mq : ℝ}
    (hMp : ∀ y, |p y| ≤ Mp) (hMq : ∀ y, |q y| ≤ Mq) (v c : ℝ) :
    SpinGlass.scalarGaussianHeat (fun y => p y - q y) v c =
      SpinGlass.scalarGaussianHeat p v c - SpinGlass.scalarGaussianHeat q v c :=
  integral_sub (integrable_heat hp hMp v c) (integrable_heat hq hMq v c)

private lemma abs_heat_le_linear {f : ℝ → ℝ} {D C : ℝ} (hD : 0 ≤ D)
    (hlin : ∀ y, |f y| ≤ C + D * |y|) {v : ℝ} (hs0 : 0 ≤ Real.sqrt v) (c : ℝ) :
    |SpinGlass.scalarGaussianHeat f v c| ≤
      (C + D * |c|) + D * Real.sqrt v * ∫ z, |z| ∂SpinGlass.standardNormal := by
  have hbd : ∀ z : ℝ, ‖f (c + Real.sqrt v * z)‖ ≤
      (C + D * |c|) + (D * Real.sqrt v) * |z| := by
    intro z
    rw [Real.norm_eq_abs]
    have h1 : |c + Real.sqrt v * z| ≤ |c| + Real.sqrt v * |z| :=
      calc |c + Real.sqrt v * z| ≤ |c| + |Real.sqrt v * z| := abs_add_le _ _
        _ = |c| + Real.sqrt v * |z| := by rw [abs_mul, abs_of_nonneg hs0]
    have h2 := mul_le_mul_of_nonneg_left h1 hD
    have h3 := hlin (c + Real.sqrt v * z)
    nlinarith
  have hg : Integrable (fun z : ℝ => (C + D * |c|) + (D * Real.sqrt v) * |z|)
      SpinGlass.standardNormal :=
    (integrable_const _).add (integrable_abs_standardNormal.const_mul _)
  have h := norm_integral_le_of_norm_le hg (ae_of_all _ hbd)
  rw [integral_add (integrable_const _) (integrable_abs_standardNormal.const_mul _),
    integral_const, integral_const_mul, probReal_univ, one_smul] at h
  unfold SpinGlass.scalarGaussianHeat
  simpa only [Real.norm_eq_abs] using h

private lemma abs_le_of_hasDerivAt {f f₁ : ℝ → ℝ} {C₁ : ℝ} (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (h₁ : ∀ x, |f₁ x| ≤ C₁) (y : ℝ) : |f y| ≤ |f 0| + C₁ * |y| := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (f := f) (f' := f₁)
    (C := C₁) (fun x _ => (hf x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs]; exact h₁ x) convex_univ (mem_univ 0) (mem_univ y)
  simp only [Real.norm_eq_abs, sub_zero] at hm
  have := abs_sub_abs_le_abs_sub (f y) (f 0)
  linarith

private lemma hasLinearGrowth_of_bdd (p : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, |p y| ≤ M) : SKMB.SpinGlass.HasLinearGrowth p := by
  unfold SKMB.SpinGlass.HasLinearGrowth
  exact ⟨M, 0, hM, le_rfl, fun y => by simpa using h y⟩

def driftKernel (f₁ f₂ : ℝ → ℝ) (u X : ℝ) : ℝ :=
  SpinGlass.BP.WIT.coshWeight 1 X * SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 + f₁ y) u (X + u) +
    SpinGlass.BP.WIT.coshWeight (-1) X *
      SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 - f₁ y) u (X - u)

private lemma abs_driftKernel_le {f₁ f₂ : ℝ → ℝ} {C₁ C₂ : ℝ} (h₁ : ∀ x, |f₁ x| ≤ C₁)
    (h₂ : ∀ x, |f₂ x| ≤ C₂) (u X : ℝ) : |driftKernel f₁ f₂ u X| ≤ C₂ / 2 + C₁ := by
  have hp : ∀ y, |f₂ y / 2 + f₁ y| ≤ C₂ / 2 + C₁ := fun y => by
    have := abs_add_le (f₂ y / 2) (f₁ y)
    rw [abs_div, abs_two] at this
    linarith [h₂ y, h₁ y]
  have hm : ∀ y, |f₂ y / 2 - f₁ y| ≤ C₂ / 2 + C₁ := fun y => by
    have := abs_sub (f₂ y / 2) (f₁ y)
    rw [abs_div, abs_two] at this
    linarith [h₂ y, h₁ y]
  have hHp := abs_heat_le_const (p := fun y => f₂ y / 2 + f₁ y) hp u (X + u)
  have hHm := abs_heat_le_const (p := fun y => f₂ y / 2 - f₁ y) hm u (X - u)
  have hw₁ := coshWeight_nonneg' 1 X
  have hw₂ := coshWeight_nonneg' (-1) X
  have hs := coshWeight_sum X
  unfold driftKernel
  calc _ ≤ |SpinGlass.BP.WIT.coshWeight 1 X *
          SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 + f₁ y) u (X + u)| +
        |SpinGlass.BP.WIT.coshWeight (-1) X *
          SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 - f₁ y) u (X - u)| := abs_add_le _ _
    _ = SpinGlass.BP.WIT.coshWeight 1 X *
          |SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 + f₁ y) u (X + u)| +
        SpinGlass.BP.WIT.coshWeight (-1) X *
          |SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 - f₁ y) u (X - u)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
    _ ≤ SpinGlass.BP.WIT.coshWeight 1 X * (C₂ / 2 + C₁) +
        SpinGlass.BP.WIT.coshWeight (-1) X * (C₂ / 2 + C₁) :=
          add_le_add (mul_le_mul_of_nonneg_left hHp hw₁) (mul_le_mul_of_nonneg_left hHm hw₂)
    _ = C₂ / 2 + C₁ := by rw [← add_mul, hs, one_mul]

private lemma integrable_doob {f : ℝ → ℝ} (hf : Continuous f) {C D : ℝ}
    (hD : 0 ≤ D) (hlin : ∀ y, |f y| ≤ C + D * |y|)
    (hid : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) f x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f d (x + d) +
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f d (x - d))
    {v d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun z : ℝ => Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z))
      SpinGlass.standardNormal := by
  have hmeas : Measurable (fun z : ℝ => Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)) :=
    (Paper.measurable_doobOperator _ f hf.measurable).comp (measurable_id.const_mul _)
  have hs0 : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hbd : ∀ z : ℝ, ‖Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)‖ ≤
      (2 * (C + D * d + D * Real.sqrt d * ∫ z, |z| ∂SpinGlass.standardNormal)) +
        (2 * D * Real.sqrt v) * |z| := by
    intro z
    rw [hid d _ hd, Real.norm_eq_abs]
    have hXabs : |Real.sqrt v * z| = Real.sqrt v * |z| := by
      rw [abs_mul, abs_of_nonneg hs0]
    have hHp := abs_heat_le_linear hD hlin (Real.sqrt_nonneg d) (Real.sqrt v * z + d)
    have hHm := abs_heat_le_linear hD hlin (Real.sqrt_nonneg d) (Real.sqrt v * z - d)
    have hp : |Real.sqrt v * z + d| ≤ |Real.sqrt v * z| + d := abs_le.2
      ⟨by linarith [neg_abs_le (Real.sqrt v * z), le_abs_self (Real.sqrt v * z)],
        by linarith [le_abs_self (Real.sqrt v * z), neg_abs_le (Real.sqrt v * z)]⟩
    have hm : |Real.sqrt v * z - d| ≤ |Real.sqrt v * z| + d := abs_le.2
      ⟨by linarith [neg_abs_le (Real.sqrt v * z), le_abs_self (Real.sqrt v * z)],
        by linarith [le_abs_self (Real.sqrt v * z), neg_abs_le (Real.sqrt v * z)]⟩
    have hDp := mul_le_mul_of_nonneg_left hp hD
    have hDm := mul_le_mul_of_nonneg_left hm hD
    have hw₁ := coshWeight_one_le (Real.sqrt v * z)
    have hw₂ := coshWeight_neg_one_le (Real.sqrt v * z)
    have hn₁ := coshWeight_nonneg' 1 (Real.sqrt v * z)
    have hn₂ := coshWeight_nonneg' (-1) (Real.sqrt v * z)
    calc _ ≤ |SpinGlass.BP.WIT.coshWeight 1 (Real.sqrt v * z) *
          SpinGlass.scalarGaussianHeat f d (Real.sqrt v * z + d)| +
          |SpinGlass.BP.WIT.coshWeight (-1) (Real.sqrt v * z) *
          SpinGlass.scalarGaussianHeat f d (Real.sqrt v * z - d)| := abs_add_le _ _
      _ = SpinGlass.BP.WIT.coshWeight 1 (Real.sqrt v * z) *
          |SpinGlass.scalarGaussianHeat f d (Real.sqrt v * z + d)| +
          SpinGlass.BP.WIT.coshWeight (-1) (Real.sqrt v * z) *
          |SpinGlass.scalarGaussianHeat f d (Real.sqrt v * z - d)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hn₁, abs_of_nonneg hn₂]
      _ ≤ |SpinGlass.scalarGaussianHeat f d (Real.sqrt v * z + d)| +
          |SpinGlass.scalarGaussianHeat f d (Real.sqrt v * z - d)| :=
          add_le_add (mul_le_of_le_one_left (abs_nonneg _) hw₁)
            (mul_le_of_le_one_left (abs_nonneg _) hw₂)
      _ ≤ 2 * (C + D * d + D * Real.sqrt d * ∫ z, |z| ∂SpinGlass.standardNormal) +
          (2 * D * Real.sqrt v) * |z| := by
          rw [hXabs] at hDp hDm
          nlinarith
  exact Integrable.mono' ((integrable_const _).add (integrable_abs_standardNormal.const_mul _))
    hmeas.aestronglyMeasurable (ae_of_all _ hbd)

private lemma doobOperator_add_bdd (v : NNReal) (ψ₁ ψ₂ : ℝ → ℝ) (m₁ : Measurable ψ₁)
    (m₂ : Measurable ψ₂) {C₁ C₂ : ℝ} (b₁ : ∀ y, ‖ψ₁ y‖ ≤ C₁) (b₂ : ∀ y, ‖ψ₂ y‖ ≤ C₂)
    (x : ℝ) :
    Paper.doobOperator v (fun y => ψ₁ y + ψ₂ y) x =
      Paper.doobOperator v ψ₁ x + Paper.doobOperator v ψ₂ x := by
  unfold Paper.doobOperator
  simp only [mul_add]
  rw [integral_add (Paper.integrable_cosh_mul_gaussianReal x v ψ₁ m₁ C₁ b₁)
    (Paper.integrable_cosh_mul_gaussianReal x v ψ₂ m₂ C₂ b₂)]
  ring

private lemma hasDerivWithinAt_doob {f f₁ f₂ : ℝ → ℝ}
    (hid : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) f x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f d (x + d) +
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f d (x - d))
    (hdr : ∀ a x d : ℝ, 0 ≤ d → HasDerivWithinAt
      (fun u => SpinGlass.scalarGaussianHeat f u (x + a * u))
      (SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2 + a * f₁ y) d (x + a * d)) (Ici 0) d)
    (X : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivWithinAt (fun u => Paper.doobOperator (Real.toNNReal u) f X)
      (driftKernel f₁ f₂ u X) (Ici 0) u := by
  have hdP := hdr 1 X u hu
  have hdM := hdr (-1) X u hu
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hdP hdM
  have hcomb := (hdP.const_mul (SpinGlass.BP.WIT.coshWeight 1 X)).add
    (hdM.const_mul (SpinGlass.BP.WIT.coshWeight (-1) X))
  unfold driftKernel
  exact hcomb.congr (fun x hx => hid x X hx) (hid u X hu)

private lemma continuous_tanh' : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext fun x => Real.tanh_eq_sinh_div_cosh x
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

private lemma doob_tanh_eq_kernel {f₁ f₂ : ℝ → ℝ} {C₁ C₂ : ℝ} (hf₁ : Continuous f₁)
    (hf₂ : Continuous f₂) (h₁ : ∀ x, |f₁ x| ≤ C₁) (h₂ : ∀ x, |f₂ x| ≤ C₂)
    (hA : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) (fun y => f₂ y / 2) x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2) d (x + d) +
        SpinGlass.BP.WIT.coshWeight (-1) x *
          SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2) d (x - d))
    (hB : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y * f₁ y) x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f₁ d (x + d) -
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f₁ d (x - d))
    {d X : ℝ} (hd : 0 ≤ d) :
    Paper.doobOperator (Real.toNNReal d) (fun y => f₂ y / 2 + Real.tanh y * f₁ y) X =
      driftKernel f₁ f₂ d X := by
  have hbd₂ : ∀ y, |f₂ y / 2| ≤ C₂ / 2 := fun y => by
    rw [abs_div, abs_two]; linarith [h₂ y]
  have hbd₃ : ∀ y, |Real.tanh y * f₁ y| ≤ C₁ := fun y => by
    rw [abs_mul]
    calc |Real.tanh y| * |f₁ y| ≤ 1 * C₁ :=
          mul_le_mul (le_of_lt (Real.abs_tanh_lt_one y)) (h₁ y) (abs_nonneg _) zero_le_one
      _ = C₁ := one_mul _
  have hcontTanh := continuous_tanh'
  have hsplit : Paper.doobOperator (Real.toNNReal d) (fun y => f₂ y / 2 + Real.tanh y * f₁ y) X =
      Paper.doobOperator (Real.toNNReal d) (fun y => f₂ y / 2) X +
        Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y * f₁ y) X :=
    doobOperator_add_bdd _ _ _ (hf₂.div_const 2).measurable
      (hcontTanh.mul hf₁).measurable (fun y => by
        rw [Real.norm_eq_abs]; exact hbd₂ y) (fun y => by
        rw [Real.norm_eq_abs]; exact hbd₃ y) X
  rw [hsplit, hA d X hd, hB d X hd]
  unfold driftKernel
  rw [heat_add_bdd (hf₂.div_const 2) hf₁ hbd₂ h₁, heat_sub_bdd (hf₂.div_const 2) hf₁ hbd₂ h₁]
  ring

theorem main : SpinGlass.BP.WIT.AveragedDoobHeatDerivative := by
  intro hShift hDrift f f₁ f₂ C₁ C₂ hf hf₁ hf₂c h₁ h₂ v d hv hd
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf₁c : Continuous f₁ := continuous_iff_continuousAt.2 fun x => (hf₁ x).continuousAt
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (h₁ 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (h₂ 0)
  have hlinf : ∀ y, |f y| ≤ |f 0| + C₁ * |y| := abs_le_of_hasDerivAt hf h₁
  have hlinf' : SKMB.SpinGlass.HasLinearGrowth f := by
    unfold SKMB.SpinGlass.HasLinearGrowth
    exact ⟨|f 0|, C₁, abs_nonneg _, hC₁, hlinf⟩
  have hlinf₁ : SKMB.SpinGlass.HasLinearGrowth f₁ := hasLinearGrowth_of_bdd f₁ hC₁ h₁
  have hf₂half : Continuous (fun y => f₂ y / 2) := hf₂c.div_const 2
  have hbd₂half : ∀ y, |f₂ y / 2| ≤ C₂ / 2 := fun y => by
    rw [abs_div, abs_two]; linarith [h₂ y]
  have hlin₂half : SKMB.SpinGlass.HasLinearGrowth (fun y => f₂ y / 2) :=
    hasLinearGrowth_of_bdd _ (by linarith) hbd₂half
  have hid : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) f x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f d (x + d) +
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f d (x - d) :=
    fun d x hd => (hShift f hfc hlinf' d x hd).1
  have hA : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) (fun y => f₂ y / 2) x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2) d (x + d) +
        SpinGlass.BP.WIT.coshWeight (-1) x *
          SpinGlass.scalarGaussianHeat (fun y => f₂ y / 2) d (x - d) :=
    fun d x hd => (hShift (fun y => f₂ y / 2) hf₂half hlin₂half d x hd).1
  have hB : ∀ d x : ℝ, 0 ≤ d → Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y * f₁ y) x =
      SpinGlass.BP.WIT.coshWeight 1 x * SpinGlass.scalarGaussianHeat f₁ d (x + d) -
        SpinGlass.BP.WIT.coshWeight (-1) x * SpinGlass.scalarGaussianHeat f₁ d (x - d) :=
    fun d x hd => (hShift f₁ hf₁c hlinf₁ d x hd).2
  have hdr := hDrift f f₁ f₂ C₁ C₂ hf hf₁ hf₂c h₁ h₂
  have hint : ∀ u : ℝ, 0 ≤ u → Integrable
      (fun z : ℝ => Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z))
      SpinGlass.standardNormal := fun u hu =>
    integrable_doob hfc hC₁ hlinf hid hu
  have hmeas : ∀ u : ℝ, Measurable
      (fun z : ℝ => Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z)) := fun u =>
    (Paper.measurable_doobOperator _ f hfc.measurable).comp (measurable_id.const_mul _)
  have hAvg : (fun u => SpinGlass.BP.WIT.averagedDoob v u f) = fun u =>
      ∫ z, Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z) ∂SpinGlass.standardNormal := by
    funext u
    simp only [SpinGlass.BP.WIT.averagedDoob, SpinGlass.scalarGaussianHeat, zero_add]
  have hAvgD : SpinGlass.BP.WIT.averagedDoob v d (fun y => f₂ y / 2 + Real.tanh y * f₁ y) =
      ∫ z, SpinGlass.W.WIT009.driftKernel f₁ f₂ d (Real.sqrt v * z) ∂SpinGlass.standardNormal := by
    simp only [SpinGlass.BP.WIT.averagedDoob, SpinGlass.scalarGaussianHeat, zero_add]
    exact integral_congr_ae (ae_of_all _ fun z =>
      doob_tanh_eq_kernel hf₁c hf₂c h₁ h₂ hA hB hd)
  refine ⟨integrable_doob hfc hC₁ hlinf hid hd, ?_⟩
  rw [hAvg, hAvgD, hasDerivWithinAt_iff_tendsto_slope]
  have hslope : slope (fun u : ℝ => ∫ z, Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z)
        ∂SpinGlass.standardNormal) d =ᶠ[𝓝[Ici 0 \ {d}] d]
      fun u : ℝ => ∫ z, (Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z) -
        Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)) / (u - d) ∂SpinGlass.standardNormal := by
    refine eventually_nhdsWithin_of_forall fun u hu => ?_
    dsimp only
    rw [slope_def_field, integral_div, integral_sub (hint u hu.1) (hint d hd)]
  have hquot : ∀ᶠ u in 𝓝[Ici 0 \ {d}] d, ∀ᵐ z ∂SpinGlass.standardNormal,
      ‖(Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z) -
        Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)) / (u - d)‖ ≤ C₂ / 2 + C₁ := by
    refine eventually_nhdsWithin_of_forall fun u hu => ae_of_all _ fun z => ?_
    have hne : u - d ≠ 0 := sub_ne_zero.2 hu.2
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Ici 0) (f := fun x => Paper.doobOperator (Real.toNNReal x) f (Real.sqrt v * z))
      (f' := fun x => driftKernel f₁ f₂ x (Real.sqrt v * z)) (C := C₂ / 2 + C₁)
      (fun x hx => hasDerivWithinAt_doob hid hdr (Real.sqrt v * z) hx)
      (fun x _ => by rw [Real.norm_eq_abs]; exact abs_driftKernel_le h₁ h₂ x _)
      (convex_Ici 0) (Set.mem_Ici.2 hd) hu.1
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact hmv
  have hlim : ∀ᵐ z ∂SpinGlass.standardNormal, Tendsto
      (fun u : ℝ => (Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z) -
        Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)) / (u - d))
      (𝓝[Ici 0 \ {d}] d) (𝓝 (driftKernel f₁ f₂ d (Real.sqrt v * z))) := by
    refine ae_of_all _ fun z => ?_
    have h := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_doob hid hdr (Real.sqrt v * z) hd)
    exact Tendsto.congr (fun u => slope_def_field _ _ _) h
  have hdc := tendsto_integral_filter_of_dominated_convergence (μ := SpinGlass.standardNormal)
    (F := fun (u : ℝ) (z : ℝ) => (Paper.doobOperator (Real.toNNReal u) f (Real.sqrt v * z) -
        Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z)) / (u - d))
    (f := fun z : ℝ => driftKernel f₁ f₂ d (Real.sqrt v * z)) (l := 𝓝[Ici 0 \ {d}] d)
    (fun _ => C₂ / 2 + C₁)
    (Eventually.of_forall fun u => (((hmeas u).sub (hmeas d)).div_const _).aestronglyMeasurable)
    hquot (integrable_const _) hlim
  exact Tendsto.congr' hslope.symm hdc

end SpinGlass.W.WIT009

end
