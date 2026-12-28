-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.PhysicalCalculus

@[expose] public section

namespace SpinGlass.W.GK004

open MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

local instance : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

local instance {I : Type} [Fintype I] : IsProbabilityMeasure (standardGaussianVector I) := by
  unfold standardGaussianVector
  infer_instance

theorem coordinatePartial_eq_fderiv {V : Type} [Fintype V] {f : (V → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (y : V → ℝ) (i : V) :
    SpinGlass.BP.GRID0.coordinatePartial f y i = fderiv ℝ f y (Pi.single i 1) := by
  unfold SpinGlass.BP.GRID0.coordinatePartial
  have hφ : HasDerivAt (fun s : ℝ ↦ Function.update y i s) (Pi.single i 1 : V → ℝ) (y i) := by
    have hfun : (fun s : ℝ ↦ Function.update y i s) =
        fun s ↦ y + (s - y i) • (Pi.single i 1 : V → ℝ) := by
      funext s
      ext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    rw [hfun]
    have h := (((hasDerivAt_id (y i)).sub_const (y i)).smul_const
      (Pi.single i (1 : ℝ) : V → ℝ)).const_add y
    simpa using h
  have hF : HasFDerivAt f (fderiv ℝ f y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact (hf y).hasFDerivAt
  exact (hF.comp_hasDerivAt (y i) hφ).deriv

theorem contDiff_coordinatePartial {V : Type} [Fintype V] {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : V) :
    ContDiff ℝ 1 (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i) := by
  have hfun : (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i) =
      fun y ↦ fderiv ℝ f y (Pi.single i 1) := by
    funext y
    exact coordinatePartial_eq_fderiv (hf.differentiable (by norm_num)) y i
  rw [hfun]
  exact (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem hasDerivAt_affine_comp {V : Type} [Fintype V] {g : (V → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (c e : V → ℝ) (a t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ g (c + (a * τ) • e)) (a * fderiv ℝ g (c + (a * t) • e) e) t := by
  have hA : HasDerivAt (fun τ : ℝ ↦ c + (a * τ) • e) (a • e) t := by
    have h := (((hasDerivAt_id t).const_mul a).smul_const e).const_add c
    simpa using h
  have h := (hg _).hasFDerivAt.comp_hasDerivAt t hA
  rw [map_smul, smul_eq_mul] at h
  exact h

theorem split_symm_other {I : Type} (i : I) (p : ℝ × ({j : I // j ≠ i} → ℝ)) (j : I) (hj : j ≠ i) :
    (SpinGlass.gaussianCoordinateSplit i).symm p j = p.2 ⟨j, hj⟩ := by
  simp [SpinGlass.gaussianCoordinateSplit, Equiv.funSplitAt, Equiv.piSplitAt, hj]

theorem split_symm_eq_add {I : Type} (i : I) (r : {j : I // j ≠ i} → ℝ) (t : ℝ) :
    (SpinGlass.gaussianCoordinateSplit i).symm (t, r) =
      (SpinGlass.gaussianCoordinateSplit i).symm (0, r) + t • (Pi.single i 1 : I → ℝ) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [SpinGlass.gaussianCoordinateSplit_symm_self]
  · rw [Pi.add_apply, Pi.smul_apply, split_symm_other _ _ j hj, split_symm_other _ _ j hj]
    simp [hj]

theorem split_symm_norm_le {V : Type} [Fintype V] (i : V) (r : {j : V // j ≠ i} → ℝ) (t : ℝ) :
    ‖(SpinGlass.gaussianCoordinateSplit i).symm (t, r)‖ ≤
      ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖ + |t| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    rw [SpinGlass.gaussianCoordinateSplit_symm_self, Real.norm_eq_abs]
    linarith [norm_nonneg ((SpinGlass.gaussianCoordinateSplit j).symm (0, r))]
  · have h1 := split_symm_other i (t, r) j hj
    have h2 := split_symm_other i (0, r) j hj
    have h3 := norm_le_pi_norm ((SpinGlass.gaussianCoordinateSplit i).symm (0, r)) j
    simp only at h1 h2
    rw [h1]
    rw [h2] at h3
    linarith [abs_nonneg t]

theorem exp_affine_le {V : Type} [Fintype V] (x z : V → ℝ) (s C : ℝ) (hC : 0 ≤ C) :
    Real.exp (C * ‖fun j ↦ x j + s * z j‖) ≤
      Real.exp (C * ‖x‖) * Real.exp (C * |s| * ‖z‖) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hnorm : ‖fun j ↦ x j + s * z j‖ ≤ ‖x‖ + |s| * ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    calc ‖x j + s * z j‖ ≤ ‖x j‖ + ‖s * z j‖ := norm_add_le _ _
      _ = ‖x j‖ + |s| * ‖z j‖ := by rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖x‖ + |s| * ‖z‖ :=
        add_le_add (norm_le_pi_norm x j)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg s))
  calc C * ‖fun j ↦ x j + s * z j‖ ≤ C * (‖x‖ + |s| * ‖z‖) := mul_le_mul_of_nonneg_left hnorm hC
    _ = C * ‖x‖ + C * |s| * ‖z‖ := by ring

theorem integrable_exp_abs_standardNormal {V : Type} [Fintype V]
    (hG : SpinGlass.BP.GK.GaussianExponentialMoment) (i : V) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun t : ℝ ↦ Real.exp (a * ‖t‖)) SpinGlass.standardNormal := by
  have hEval : MeasurePreserving (fun g : V → ℝ ↦ g i) (standardGaussianVector V)
      SpinGlass.standardNormal :=
    measurePreserving_eval (μ := fun _ : V ↦ SpinGlass.standardNormal) i
  have hint : Integrable (fun g : V → ℝ ↦ Real.exp (a * ‖g i‖)) (standardGaussianVector V) := by
    refine Integrable.mono' (hG V a) (by fun_prop : Continuous fun g : V → ℝ ↦
      Real.exp (a * ‖g i‖)).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (norm_le_pi_norm g i) ha)
  have hψ : Integrable (fun t : ℝ ↦ Real.exp (a * ‖t‖))
      (Measure.map (fun g : V → ℝ ↦ g i) (standardGaussianVector V)) :=
    (integrable_map_measure (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (a * ‖t‖)).aestronglyMeasurable (measurable_pi_apply i).aemeasurable).2 hint
  rw [hEval.map_eq] at hψ
  exact hψ

theorem fiber_ibp {u u' : ℝ → ℝ} (hd : ∀ t, HasDerivAt u (u' t) t)
    (hi : Integrable u SpinGlass.standardNormal)
    (hxi : Integrable (fun t ↦ t * u t) SpinGlass.standardNormal)
    (hdi : Integrable u' SpinGlass.standardNormal) :
    (∫ t, t * u t ∂SpinGlass.standardNormal) = ∫ t, u' t ∂SpinGlass.standardNormal := by
  have hder : deriv u = u' := funext fun t ↦ (hd t).deriv
  have h := SpinGlass.standardNormal_integral_mul_eq_integral_deriv
    (f := u) (fun t ↦ (hd t).differentiableAt) hi hxi (by rw [hder]; exact hdi)
  rw [hder] at h
  exact h

theorem main : SpinGlass.BP.GK.HeatCoordinateIBP := by
  intro hG V _ f hf x s i
  obtain ⟨hC2, C, hC0, hbd⟩ := hf
  have hGc : Continuous (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i) :=
    (contDiff_coordinatePartial hC2 i).continuous
  have hHfun : (fun y ↦ SpinGlass.BP.GRID0.fieldHessian f y i i) =
      fun y ↦ fderiv ℝ (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i) y (Pi.single i 1) :=
    funext fun y ↦ coordinatePartial_eq_fderiv
      ((contDiff_coordinatePartial hC2 i).differentiable (by norm_num)) y i
  have hHc : Continuous (fun y ↦ SpinGlass.BP.GRID0.fieldHessian f y i i) := by
    rw [hHfun]
    exact ((contDiff_coordinatePartial hC2 i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  have hGb : ∀ y : V → ℝ, |SpinGlass.BP.GRID0.coordinatePartial f y i| ≤
      C * Real.exp (C * ‖y‖) := fun y ↦ (hbd y).2.1 i
  have hHb : ∀ y : V → ℝ, |SpinGlass.BP.GRID0.fieldHessian f y i i| ≤
      C * Real.exp (C * ‖y‖) := fun y ↦ (hbd y).2.2 i i
  have hcontY : Continuous (fun z : V → ℝ ↦ fun j ↦ x j + s * z j) := by fun_prop

  have hO1 : Integrable (fun z : V → ℝ ↦ z i *
      SpinGlass.BP.GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i)
      (standardGaussianVector V) := by
    refine Integrable.mono' ((hG V (C * |s| + 1)).const_mul (C * Real.exp (C * ‖x‖)))
      ((continuous_apply i).mul (hGc.comp hcontY)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |z i| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm z i
    have h2 : |SpinGlass.BP.GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i| ≤
        C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| * ‖z‖)) :=
      (hGb _).trans (mul_le_mul_of_nonneg_left (exp_affine_le x z s C hC0) hC0)
    have h3 : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖, norm_nonneg z]
    have h4 : Real.exp ((C * |s| + 1) * ‖z‖) = Real.exp ‖z‖ * Real.exp (C * |s| * ‖z‖) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc |z i| * |SpinGlass.BP.GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i|
        ≤ ‖z‖ * (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| * ‖z‖))) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ ≤ Real.exp ‖z‖ * (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| * ‖z‖))) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg hC0 (by positivity))
      _ = (C * Real.exp (C * ‖x‖)) * Real.exp ((C * |s| + 1) * ‖z‖) := by
          rw [h4]
          ring
  have hO2 : Integrable (fun z : V → ℝ ↦
      SpinGlass.BP.GRID0.fieldHessian f (fun j ↦ x j + s * z j) i i)
      (standardGaussianVector V) := by
    refine Integrable.mono' ((hG V (C * |s|)).const_mul (C * Real.exp (C * ‖x‖)))
      ((hHc.comp hcontY)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |SpinGlass.BP.GRID0.fieldHessian f (fun j ↦ x j + s * z j) i i|
        ≤ C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| * ‖z‖)) :=
          (hHb _).trans (mul_le_mul_of_nonneg_left (exp_affine_le x z s C hC0) hC0)
      _ = (C * Real.exp (C * ‖x‖)) * Real.exp (C * |s| * ‖z‖) := by ring

  have hfib_exp : ∀ (r : {j : V // j ≠ i} → ℝ) (t : ℝ),
      Real.exp (C * ‖fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j‖) ≤
        Real.exp (C * ‖x‖) * Real.exp (C * |s| * ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖)
          * Real.exp (C * |s| * ‖t‖) := by
    intro r t
    calc _ ≤ Real.exp (C * ‖x‖) * Real.exp (C * |s| *
          ‖(SpinGlass.gaussianCoordinateSplit i).symm (t, r)‖) := exp_affine_le x _ s C hC0
      _ ≤ Real.exp (C * ‖x‖) * Real.exp (C * |s| *
          (‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖ + |t|)) := by
          gcongr
          exact split_symm_norm_le i r t
      _ = Real.exp (C * ‖x‖) * Real.exp (C * |s| *
          ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖) * Real.exp (C * |s| * ‖t‖) := by
          simp only [Real.norm_eq_abs, ← Real.exp_add]
          congr 1
          ring

  have hfib : ∀ r : {j : V // j ≠ i} → ℝ,
      (∫ t, t * SpinGlass.BP.GRID0.coordinatePartial f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i
          ∂SpinGlass.standardNormal) =
        ∫ t, s * SpinGlass.BP.GRID0.fieldHessian f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i i
          ∂SpinGlass.standardNormal := by
    intro r
    have hpath : ∀ t : ℝ, (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) =
        (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (0, r) j) +
          (s * t) • (Pi.single i 1 : V → ℝ) := by
      intro t
      funext j
      rw [split_symm_eq_add]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcontT : Continuous (fun t : ℝ ↦
        (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j)) := by
      have hfun : (fun t : ℝ ↦ (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j))
          = fun t : ℝ ↦ (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (0, r) j) +
            (s * t) • (Pi.single i 1 : V → ℝ) := funext hpath
      rw [hfun]
      fun_prop
    have hg : Differentiable ℝ (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i) :=
      (contDiff_coordinatePartial hC2 i).differentiable (by norm_num)
    have hH : ∀ y : V → ℝ, SpinGlass.BP.GRID0.fieldHessian f y i i =
        fderiv ℝ (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i) y (Pi.single i 1) :=
      fun y ↦ coordinatePartial_eq_fderiv hg y i
    have hd : ∀ t : ℝ, HasDerivAt
        (fun τ ↦ SpinGlass.BP.GRID0.coordinatePartial f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (τ, r) j) i)
        (s * SpinGlass.BP.GRID0.fieldHessian f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i i) t := by
      intro t
      have hfun : (fun τ ↦ SpinGlass.BP.GRID0.coordinatePartial f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (τ, r) j) i) =
          fun τ ↦ (fun y ↦ SpinGlass.BP.GRID0.coordinatePartial f y i)
            ((fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (0, r) j) +
              (s * τ) • (Pi.single i 1 : V → ℝ)) := by
        funext τ
        rw [hpath τ]
      rw [hfun, hH, hpath t]
      exact hasDerivAt_affine_comp hg _ _ s t

    have hbound : ∀ t : ℝ,
        |SpinGlass.BP.GRID0.coordinatePartial f
            (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i| ≤
          (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
            ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖))) * Real.exp (C * |s| * ‖t‖) ∧
        |SpinGlass.BP.GRID0.fieldHessian f
            (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i i| ≤
          (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
            ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖))) * Real.exp (C * |s| * ‖t‖) := by
      intro t
      have hy := hfib_exp r t
      have hC := mul_le_mul_of_nonneg_left hy hC0
      exact ⟨(hGb _).trans (by linarith [hC, mul_assoc C (Real.exp (C * ‖x‖)) (Real.exp (C * |s| * ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖) * Real.exp (C * |s| * ‖t‖))]),
        (hHb _).trans (by linarith [hC, mul_assoc C (Real.exp (C * ‖x‖)) (Real.exp (C * |s| * ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖) * Real.exp (C * |s| * ‖t‖))])⟩
    have hu_meas : Continuous (fun t : ℝ ↦
        SpinGlass.BP.GRID0.coordinatePartial f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i) :=
      continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
    have hu'_meas : Continuous (fun t : ℝ ↦ s * SpinGlass.BP.GRID0.fieldHessian f
        (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i i) :=
      continuous_const.mul (hHc.comp hcontT)
    have ha : 0 ≤ C * |s| := mul_nonneg hC0 (abs_nonneg s)
    have hu_int : Integrable (fun t : ℝ ↦
        SpinGlass.BP.GRID0.coordinatePartial f
          (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i)
        SpinGlass.standardNormal := by
      refine Integrable.mono' ((integrable_exp_abs_standardNormal hG i ha).const_mul
        (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
          ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖)))) hu_meas.aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hbound t).1
    have hxi : Integrable (fun t : ℝ ↦ t * SpinGlass.BP.GRID0.coordinatePartial f
        (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i)
        SpinGlass.standardNormal := by
      have ha' : 0 ≤ C * |s| + 1 := by linarith [mul_nonneg hC0 (abs_nonneg s)]
      refine Integrable.mono' ((integrable_exp_abs_standardNormal hG i ha').const_mul
        (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
          ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖)))) (continuous_id.mul hu_meas).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |t| ≤ Real.exp ‖t‖ := by
        rw [← Real.norm_eq_abs]
        linarith [Real.add_one_le_exp ‖t‖, norm_nonneg t]
      have h2 : Real.exp ((C * |s| + 1) * ‖t‖) = Real.exp ‖t‖ * Real.exp (C * |s| * ‖t‖) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc |t| * |SpinGlass.BP.GRID0.coordinatePartial f
            (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i|
          ≤ Real.exp ‖t‖ * ((C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
              ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖))) * Real.exp (C * |s| * ‖t‖)) :=
            mul_le_mul h1 (hbound t).1 (abs_nonneg _) (Real.exp_pos _).le
        _ = (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
              ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖))) *
              Real.exp ((C * |s| + 1) * ‖t‖) := by
            rw [h2]
            ring
    have hdi : Integrable (fun t : ℝ ↦ s * SpinGlass.BP.GRID0.fieldHessian f
        (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i i)
        SpinGlass.standardNormal := by
      refine Integrable.mono' ((integrable_exp_abs_standardNormal hG i ha).const_mul
        (|s| * (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
          ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖))))) hu'_meas.aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |s| * |SpinGlass.BP.GRID0.fieldHessian f
            (fun j ↦ x j + s * (SpinGlass.gaussianCoordinateSplit i).symm (t, r) j) i i|
          ≤ |s| * ((C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
              ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖))) * Real.exp (C * |s| * ‖t‖)) :=
            mul_le_mul_of_nonneg_left (hbound t).2 (abs_nonneg s)
        _ = (|s| * (C * (Real.exp (C * ‖x‖) * Real.exp (C * |s| *
              ‖(SpinGlass.gaussianCoordinateSplit i).symm (0, r)‖)))) *
              Real.exp (C * |s| * ‖t‖) := by ring
    exact fiber_ibp hd hu_int hxi hdi

  have hsplit1 := integral_standardGaussianVector_split i
    (fun z : V → ℝ ↦ z i * SpinGlass.BP.GRID0.coordinatePartial f
      (fun j ↦ x j + s * z j) i) hO1
  have hsplit2 := integral_standardGaussianVector_split i
    (fun z : V → ℝ ↦ SpinGlass.BP.GRID0.fieldHessian f (fun j ↦ x j + s * z j) i i) hO2
  beta_reduce at hsplit1 hsplit2
  rw [hsplit1, hsplit2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  simp only [SpinGlass.gaussianCoordinateSplit_symm_self]
  rw [hfib r, integral_const_mul]

end

end SpinGlass.W.GK004
