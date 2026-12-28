-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridPenalty

@[expose] public section

namespace SpinGlass

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

noncomputable section

private local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

private theorem lipschitzWith_one_of_sub_le {f : ℝ → ℝ}
    (h : ∀ x y, f x - f y ≤ |x - y|) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  refine abs_le.2 ⟨?_, h x y⟩
  have h' := h y x
  rw [abs_sub_comm y x] at h'
  linarith

private theorem abs_sub_le_of_lipschitzWith_one {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hf.dist_le_mul x y

theorem lipschitzWith_one_log_two_cosh :
    LipschitzWith 1 (fun x : ℝ ↦ Real.log (2 * Real.cosh x)) := by
  apply lipschitzWith_one_of_sub_le
  intro x y
  have hZ (u : ℝ) : 0 < 2 * Real.cosh u := mul_pos (by norm_num) (Real.cosh_pos u)
  have hForward : x ≤ |x - y| + y := by linarith [le_abs_self (x - y)]
  have hBackward : -x ≤ |x - y| + -y := by linarith [neg_abs_le (x - y)]
  have hExp : 2 * Real.cosh x ≤ Real.exp |x - y| * (2 * Real.cosh y) := by
    calc
      _ = Real.exp x + Real.exp (-x) := by rw [Real.cosh_eq]; ring
      _ ≤ Real.exp (|x - y| + y) + Real.exp (|x - y| + -y) :=
        add_le_add (Real.exp_le_exp.mpr hForward) (Real.exp_le_exp.mpr hBackward)
      _ = _ := by
        rw [Real.cosh_eq, Real.exp_add, Real.exp_add]
        ring
  calc
    _ ≤ Real.log (Real.exp |x - y| * (2 * Real.cosh y)) - Real.log (2 * Real.cosh y) :=
      sub_le_sub_right (Real.log_le_log (hZ x) hExp) _
    _ = _ := by
      rw [Real.log_mul (Real.exp_ne_zero _) (hZ y).ne', Real.log_exp, add_sub_cancel_right]

private theorem abs_gaussianShift_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (s x z : ℝ) : |f (x + s * z)| ≤ |f x| + |s| * |z| := by
  have h := abs_sub_le_of_lipschitzWith_one hf (x + s * z) x
  rw [show x + s * z - x = s * z by ring, abs_mul] at h
  calc
    _ = |(f (x + s * z) - f x) + f x| := by rw [sub_add_cancel]
    _ ≤ |s| * |z| + |f x| := (abs_add_le _ _).trans (add_le_add h le_rfl)
    _ = _ := add_comm _ _

theorem integrable_gaussianShift_of_lipschitzWith_one {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (s x : ℝ) : Integrable (fun z ↦ f (x + s * z)) standardNormal := by
  have hZ : Integrable (fun z : ℝ ↦ |z|) standardNormal := by
    have h : Integrable id (gaussianReal 0 1) :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    exact h.abs
  have hI : Integrable (fun z : ℝ ↦ |f x| + |s| * |z|) standardNormal :=
    (integrable_const _).add (hZ.const_mul _)
  have hMeas : Continuous (fun z : ℝ ↦ f (x + s * z)) :=
    hf.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  exact hI.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
    simpa only [Real.norm_eq_abs] using abs_gaussianShift_le hf s x z)

theorem integrable_exp_gaussianShift_of_lipschitzWith_one {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (a s x : ℝ) (ha : 0 ≤ a) :
    Integrable (fun z ↦ Real.exp (a * f (x + s * z))) standardNormal := by
  let B := Real.exp (a * |f x|)
  let D := a * |s|
  have hI (c : ℝ) : Integrable (fun z : ℝ ↦ Real.exp (c * z)) standardNormal :=
    integrable_exp_mul_gaussianReal c
  have hMajor : Integrable (fun z : ℝ ↦ B * (Real.exp (D * z) + Real.exp (-D * z)))
      standardNormal := ((hI D).add (hI (-D))).const_mul B
  have hF : Continuous (fun z : ℝ ↦ f (x + s * z)) :=
    hf.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hProd : Continuous (fun z : ℝ ↦ a * f (x + s * z)) := continuous_const.mul hF
  have hCont : Continuous (fun z : ℝ ↦ Real.exp (a * f (x + s * z))) :=
    Real.continuous_exp.comp hProd
  apply hMajor.mono' hCont.aestronglyMeasurable
  refine ae_of_all _ fun z ↦ ?_
  have hAt : f (x + s * z) ≤ |f x| + |s| * |z| :=
    (le_abs_self _).trans (abs_gaussianShift_le hf s x z)
  have hAbsExp : Real.exp (D * |z|) ≤ Real.exp (D * z) + Real.exp (-D * z) := by
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg (lt_of_not_ge hz), mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (a * (|f x| + |s| * |z|)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAt ha)
    _ = B * Real.exp (D * |z|) := by rw [mul_add, ← mul_assoc, Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left hAbsExp (Real.exp_pos _).le

theorem lipschitzWith_one_gaussianGridStep {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (a s : ℝ) : LipschitzWith 1 (fun x : ℝ ↦
      if 0 < a then a⁻¹ * Real.log (∫ z, Real.exp (a * f (x + s * z)) ∂standardNormal)
      else ∫ z, f (x + s * z) ∂standardNormal) := by
  apply lipschitzWith_one_of_sub_le
  intro x y
  have hPoint (z : ℝ) : f (x + s * z) - f (y + s * z) ≤ |x - y| := by
    have h := abs_sub_le_of_lipschitzWith_one hf (x + s * z) (y + s * z)
    rw [show x + s * z - (y + s * z) = x - y by ring] at h
    exact (le_abs_self _).trans h
  by_cases ha : 0 < a
  · simp only [ha, ite_true]
    let Q (u : ℝ) := ∫ z, Real.exp (a * f (u + s * z)) ∂standardNormal
    have hI (u : ℝ) : Integrable (fun z ↦ Real.exp (a * f (u + s * z))) standardNormal :=
      integrable_exp_gaussianShift_of_lipschitzWith_one hf a s u ha.le
    have hPos (u : ℝ) : 0 < Q u := integral_exp_pos (hI u)
    have hOrdered : Q x ≤ Real.exp (a * |x - y|) * Q y := by
      calc
        _ ≤ ∫ z, Real.exp (a * |x - y|) * Real.exp (a * f (y + s * z)) ∂standardNormal := by
          refine integral_mono (hI x) ((hI y).const_mul _) fun z ↦ ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (sub_le_iff_le_add.mp (hPoint z)) ha.le
        _ = _ := integral_const_mul _ _
    have hLog := Real.log_le_log (hPos x) hOrdered
    rw [Real.log_mul (Real.exp_ne_zero _) (hPos y).ne', Real.log_exp] at hLog
    have hDiff : Real.log (Q x) - Real.log (Q y) ≤ a * |x - y| :=
      sub_le_iff_le_add.mpr hLog
    change a⁻¹ * Real.log (Q x) - a⁻¹ * Real.log (Q y) ≤ _
    calc
      _ = (Real.log (Q x) - Real.log (Q y)) / a := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hDiff)
  · simp only [ha, ite_false]
    have hI (u : ℝ) := integrable_gaussianShift_of_lipschitzWith_one hf s u
    rw [← integral_sub (hI x) (hI y)]
    calc
      _ ≤ ∫ _ : ℝ, |x - y| ∂standardNormal :=
        integral_mono ((hI x).sub (hI y)) (integrable_const _) hPoint
      _ = _ := by simp

theorem lipschitzWith_one_gridValue (t : ℝ) (η : OrderParameter) (levels : List ℝ) :
    LipschitzWith 1 (gridValue t η levels) := by
  induction levels with
  | nil =>
    exact lipschitzWith_one_log_two_cosh
  | cons q levels ih =>
    cases levels with
    | nil =>
      exact lipschitzWith_one_log_two_cosh
    | cons r levels =>
      exact lipschitzWith_one_gaussianGridStep ih (cumulative η q) (Real.sqrt (t * (r - q)))

theorem lipschitzWith_one_fixedFieldGridExtension {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hU : IsFixedFieldGridExtension t U) (η : OrderParameter) : LipschitzWith 1 (U η) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hApprox := scalarTrialApproximation_tendsto η
  have hx := ((hU.1 x).tendsto η).comp hApprox
  have hy := ((hU.1 y).tendsto η).comp hApprox
  have hBound : ∀ᶠ n in atTop,
      dist (U (scalarTrialApproximation η n) x) (U (scalarTrialApproximation η n) y) ≤
        (1 : ℝ≥0) * dist x y := by
    refine Eventually.of_forall fun n ↦ ?_
    simp only [hU.2 _ _ (scalarTrialApproximation_isTrialGrid η n)]
    exact (lipschitzWith_one_gridValue t (scalarTrialApproximation η n) (scalarTrialNodes n)).dist_le_mul x y
  exact le_of_tendsto (hx.dist hy) hBound

theorem scalarGridConstruction_of_extension {t : ℝ} {U : OrderParameter → ℝ → ℝ}
    (hU : IsFixedFieldGridExtension t U) : ScalarGridConstruction t U :=
  scalarGridConstruction_of_fixedFieldExtension hU (lipschitzWith_one_fixedFieldGridExtension hU)

end

end SpinGlass
