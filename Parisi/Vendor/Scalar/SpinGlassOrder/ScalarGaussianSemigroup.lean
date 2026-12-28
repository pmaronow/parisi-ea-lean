-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz
public import Mathlib.MeasureTheory.Group.IntegralConvolution

@[expose] public section

namespace SpinGlass

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory NNReal

noncomputable section

def scalarGaussianAverage (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f (x + z) ∂gaussianReal 0 v

def scalarGaussianTilt (a : ℝ) (v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < a then a⁻¹ * Real.log (scalarGaussianAverage v (fun y ↦ Real.exp (a * f y)) x)
  else scalarGaussianAverage v f x

private theorem standardNormal_scale_preserving (v : ℝ≥0) :
    MeasurePreserving (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) standardNormal (gaussianReal 0 v) := by
  refine ⟨measurable_const.mul measurable_id, ?_⟩
  rw [standardNormal, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.property)

theorem scalarGaussianAverage_eq_standardNormal (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) (x : ℝ) :
    scalarGaussianAverage v f x = ∫ z, f (x + Real.sqrt (v : ℝ) * z) ∂standardNormal := by
  have hMap := standardNormal_scale_preserving v
  have hF : Measurable (fun z ↦ f (x + z)) := hf.comp (measurable_const.add measurable_id)
  unfold scalarGaussianAverage
  rw [← hMap.map_eq, integral_map hMap.aemeasurable hF.aestronglyMeasurable]

theorem integrable_scalarGaussianShift_iff (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) (x : ℝ) :
    Integrable (fun z ↦ f (x + z)) (gaussianReal 0 v) ↔
      Integrable (fun z ↦ f (x + Real.sqrt (v : ℝ) * z)) standardNormal := by
  have hMap := standardNormal_scale_preserving v
  have hF : Measurable (fun z ↦ f (x + z)) := hf.comp (measurable_const.add measurable_id)
  rw [← hMap.map_eq]
  exact integrable_map_measure hF.aestronglyMeasurable hMap.aemeasurable

theorem scalarGaussianTilt_eq_standardNormal (a : ℝ) (v : ℝ≥0) {f : ℝ → ℝ}
    (hf : Measurable f) (x : ℝ) :
    scalarGaussianTilt a v f x =
      if 0 < a then a⁻¹ * Real.log
        (∫ z, Real.exp (a * f (x + Real.sqrt (v : ℝ) * z)) ∂standardNormal)
      else ∫ z, f (x + Real.sqrt (v : ℝ) * z) ∂standardNormal := by
  have hTiltMeas : Measurable (fun y : ℝ ↦ Real.exp (a * f y)) :=
    (measurable_const.mul hf).exp
  unfold scalarGaussianTilt
  rw [scalarGaussianAverage_eq_standardNormal v hf x,
    scalarGaussianAverage_eq_standardNormal v hTiltMeas x]

theorem scalarGaussianTilt_zeroVariance (a : ℝ) (f : ℝ → ℝ) :
    scalarGaussianTilt a 0 f = f := by
  funext x
  by_cases ha : 0 < a
  · simp only [scalarGaussianTilt, ha, ite_true, scalarGaussianAverage, gaussianReal_zero_var,
      integral_dirac, add_zero, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · simp only [scalarGaussianTilt, ha, ite_false, scalarGaussianAverage, gaussianReal_zero_var,
      integral_dirac, add_zero]

theorem scalarGaussianAverage_add (u v : ℝ≥0) (f : ℝ → ℝ) (x : ℝ)
    (hf : Integrable (fun z ↦ f (x + z)) (gaussianReal 0 (u + v))) :
    scalarGaussianAverage u (scalarGaussianAverage v f) x = scalarGaussianAverage (u + v) f x := by
  have hConv : (gaussianReal 0 u) ∗ (gaussianReal 0 v) = gaussianReal 0 (u + v) := by
    simpa only [zero_add] using (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := u) (v₂ := v))
  have h : Integrable (fun z ↦ f (x + z)) ((gaussianReal 0 u) ∗ (gaussianReal 0 v)) := hConv ▸ hf
  have hi := integral_conv h
  rw [hConv] at hi
  simpa only [scalarGaussianAverage, add_assoc] using hi.symm

theorem scalarGaussianTilt_add (a : ℝ) (u v : ℝ≥0) (f : ℝ → ℝ)
    (hf : LipschitzWith 1 f) :
    scalarGaussianTilt a u (scalarGaussianTilt a v f) = scalarGaussianTilt a (u + v) f := by
  funext x
  have hM : Measurable f := hf.continuous.measurable
  by_cases ha : 0 < a
  · let g (y : ℝ) := Real.exp (a * f y)
    have hg : Measurable g := (measurable_const.mul hM).exp
    have hI (w : ℝ≥0) (y : ℝ) : Integrable (fun z ↦ g (y + z)) (gaussianReal 0 w) :=
      (integrable_scalarGaussianShift_iff w hg y).2
        (integrable_exp_gaussianShift_of_lipschitzWith_one hf a (Real.sqrt (w : ℝ)) y ha.le)
    have hPos (y : ℝ) : 0 < scalarGaussianAverage v g y := integral_exp_pos (hI v y)
    have hExp (y : ℝ) : Real.exp (a * (a⁻¹ * Real.log (scalarGaussianAverage v g y))) =
        scalarGaussianAverage v g y := by
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, Real.exp_log (hPos y)]
    simp only [scalarGaussianTilt, ha, ite_true]
    change a⁻¹ * Real.log (scalarGaussianAverage u
      (fun y ↦ Real.exp (a * (a⁻¹ * Real.log (scalarGaussianAverage v g y)))) x) =
        a⁻¹ * Real.log (scalarGaussianAverage (u + v) g x)
    simp only [hExp, scalarGaussianAverage_add u v g x (hI (u + v) x)]
  · have hZero : scalarGaussianTilt a v f = scalarGaussianAverage v f := by
      funext y
      simp only [scalarGaussianTilt, ha, ite_false]
    simp only [scalarGaussianTilt, ha, ite_false, hZero]
    exact scalarGaussianAverage_add u v f x ((integrable_scalarGaussianShift_iff _ hM x).2
      (integrable_gaussianShift_of_lipschitzWith_one hf _ x))

private theorem gridValue_cons_cons_eq_scalarGaussianTilt (t : ℝ) (η : OrderParameter)
    (q r : ℝ) (levels : List ℝ) (hStep : 0 ≤ t * (r - q)) :
    gridValue t η (q :: r :: levels) =
      scalarGaussianTilt (cumulative η q) (Real.toNNReal (t * (r - q))) (gridValue t η (r :: levels)) := by
  funext x
  rw [scalarGaussianTilt_eq_standardNormal _ _
    (lipschitzWith_one_gridValue t η (r :: levels)).continuous.measurable]
  simp only [gridValue, Real.coe_toNNReal _ hStep]

theorem gridValue_insert_same_mass (t : ℝ) (η : OrderParameter) (q r p : ℝ)
    (levels : List ℝ) (ht : 0 ≤ t) (hqr : q ≤ r) (hrp : r ≤ p)
    (hMass : cumulative η r = cumulative η q) :
    gridValue t η (q :: r :: p :: levels) = gridValue t η (q :: p :: levels) := by
  have h₁ : 0 ≤ t * (r - q) := mul_nonneg ht (sub_nonneg.mpr hqr)
  have h₂ : 0 ≤ t * (p - r) := mul_nonneg ht (sub_nonneg.mpr hrp)
  have h₃ : 0 ≤ t * (p - q) := mul_nonneg ht (sub_nonneg.mpr (hqr.trans hrp))
  have hAdd : Real.toNNReal (t * (r - q)) + Real.toNNReal (t * (p - r)) =
      Real.toNNReal (t * (p - q)) := by
    apply NNReal.eq
    simp only [NNReal.coe_add, Real.coe_toNNReal _ h₁, Real.coe_toNNReal _ h₂, Real.coe_toNNReal _ h₃]
    ring
  rw [gridValue_cons_cons_eq_scalarGaussianTilt t η q r (p :: levels) h₁,
    gridValue_cons_cons_eq_scalarGaussianTilt t η r p levels h₂, hMass,
    scalarGaussianTilt_add _ _ _ _ (lipschitzWith_one_gridValue t η (p :: levels)), hAdd,
    ← gridValue_cons_cons_eq_scalarGaussianTilt t η q p levels h₃]

theorem cumulative_eq_of_no_mass_between (η : OrderParameter) (q r : ℝ) (hqr : q ≤ r)
    (h0 : (η : Measure (Icc (0 : ℝ) 1)) {s | q < (s : ℝ) ∧ (s : ℝ) ≤ r} = 0) :
    cumulative η r = cumulative η q := by
  let μ : Measure (Icc (0 : ℝ) 1) := (η : Measure _)
  let A : Set (Icc (0 : ℝ) 1) := {s | (s : ℝ) ≤ q}
  let B : Set (Icc (0 : ℝ) 1) := {s | (s : ℝ) ≤ r}
  have hA : MeasurableSet A := measurableSet_le measurable_subtype_coe measurable_const
  have hAB : A ⊆ B := fun s hs ↦ (show (s : ℝ) ≤ q from hs).trans hqr
  have hSet : B \ A = {s : Icc (0 : ℝ) 1 | q < (s : ℝ) ∧ (s : ℝ) ≤ r} := by
    ext s
    change ((s : ℝ) ≤ r ∧ ¬ (s : ℝ) ≤ q) ↔ (q < (s : ℝ) ∧ (s : ℝ) ≤ r)
    rw [not_le, and_comm]
  have hEq : μ B = μ A := by
    calc
      _ = μ A + μ (B \ A) := by
        rw [measure_add_sdiff hA.nullMeasurableSet, union_eq_right.2 hAB]
      _ = _ := by rw [hSet, show μ _ = 0 from h0, add_zero]
  exact congrArg ENNReal.toReal hEq

theorem gridValue_insert_mass_free (t : ℝ) (η : OrderParameter) (q r p : ℝ)
    (levels : List ℝ) (ht : 0 ≤ t) (hqr : q ≤ r) (hrp : r ≤ p)
    (h0 : (η : Measure (Icc (0 : ℝ) 1)) {s | q < (s : ℝ) ∧ (s : ℝ) ≤ r} = 0) :
    gridValue t η (q :: r :: p :: levels) = gridValue t η (q :: p :: levels) :=
  gridValue_insert_same_mass t η q r p levels ht hqr hrp (cumulative_eq_of_no_mass_between η q r hqr h0)

private theorem gridValue_prepend_congr {t : ℝ} {η : OrderParameter}
    (r q : ℝ) (left right : List ℝ)
    (h : gridValue t η (q :: left) = gridValue t η (q :: right)) :
    gridValue t η (r :: q :: left) = gridValue t η (r :: q :: right) := by
  funext x
  simp only [gridValue, h]

private theorem gridValue_prefix_congr {t : ℝ} {η : OrderParameter}
    (earlier : List ℝ) (q : ℝ) (left right : List ℝ)
    (h : gridValue t η (q :: left) = gridValue t η (q :: right)) :
    gridValue t η (earlier ++ (q :: left)) = gridValue t η (earlier ++ (q :: right)) := by
  induction earlier with
  | nil => simpa only [List.nil_append] using h
  | cons r earlier ih =>
    cases earlier with
    | nil => simpa only [List.nil_append, List.cons_append] using gridValue_prepend_congr r q left right h
    | cons s earlier =>
      simpa only [List.cons_append] using
        gridValue_prepend_congr r s (earlier ++ (q :: left)) (earlier ++ (q :: right)) ih

theorem gridValue_insert_mass_free_in_grid (t : ℝ) (η : OrderParameter) (q r p : ℝ)
    (earlier levels : List ℝ) (ht : 0 ≤ t) (hqr : q ≤ r) (hrp : r ≤ p)
    (h0 : (η : Measure (Icc (0 : ℝ) 1)) {s | q < (s : ℝ) ∧ (s : ℝ) ≤ r} = 0) :
    gridValue t η (earlier ++ (q :: r :: p :: levels)) =
      gridValue t η (earlier ++ (q :: p :: levels)) :=
  gridValue_prefix_congr earlier q (r :: p :: levels) (p :: levels)
    (gridValue_insert_mass_free t η q r p levels ht hqr hrp h0)

end

end SpinGlass
