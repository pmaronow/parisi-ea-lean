-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK005

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff Classical
open SpinGlass.BP SpinGlass.BP.GK

noncomputable section

section Helpers

variable {V : Type} [Fintype V]

local instance : IsProbabilityMeasure standardNormal := by
  unfold standardNormal
  infer_instance

local instance : IsProbabilityMeasure (SpinGlass.standardGaussianVector V) := by
  unfold SpinGlass.standardGaussianVector
  infer_instance

theorem coordinatePartial_eq_fderiv {g : (V → ℝ) → ℝ} {x : V → ℝ}
    (hg : DifferentiableAt ℝ g x) (i : V) :
    GRID0.coordinatePartial g x i = fderiv ℝ g x (Pi.single i (1 : ℝ)) := by
  let c : ℝ → V → ℝ := fun s ↦ x + (s - x i) • (Pi.single i (1 : ℝ) : V → ℝ)
  have hupd : (fun s ↦ Function.update x i s) = c := by
    funext s
    funext j
    by_cases h : j = i
    · simp [c, h]
    · simp [c, h]
  have hcd : HasDerivAt c (Pi.single i (1 : ℝ)) (x i) := by
    have h1 := (((hasDerivAt_id (x i)).sub_const (x i)).smul_const
      (Pi.single i (1 : ℝ) : V → ℝ)).const_add x
    simpa [c] using h1
  have hxc : x = c (x i) := by
    funext j
    by_cases h : j = i
    · simp [c, h]
    · simp [c, h]
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt_of_eq (x := x i) hcd hxc
  have hfun : (fun s ↦ g (Function.update x i s)) = g ∘ c := by
    rw [← hupd]
    rfl
  unfold GRID0.coordinatePartial
  rw [hfun]
  exact hcomp.deriv

theorem fieldHessian_eq_fderiv {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : V → ℝ) (i j : V) :
    GRID0.fieldHessian f x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ))) x (Pi.single j (1 : ℝ)) := by
  have hG1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ))) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h1 : (fun y ↦ GRID0.coordinatePartial f y i) =
      fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ)) :=
    funext fun y ↦ coordinatePartial_eq_fderiv (hf.differentiable (by norm_num) y) i
  simp only [GRID0.fieldHessian]
  rw [h1]
  exact coordinatePartial_eq_fderiv (hG1.differentiable (by norm_num) x) j

theorem continuous_fieldHessian {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : V) :
    Continuous fun x ↦ GRID0.fieldHessian f x i j := by
  have hG1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ))) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h2 : (fun x ↦ GRID0.fieldHessian f x i j) =
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single i (1 : ℝ))) x (Pi.single j (1 : ℝ)) :=
    funext fun x ↦ fieldHessian_eq_fderiv hf x i j
  rw [h2]
  exact (hG1.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem fieldLaplacian_eq_sum (f : (V → ℝ) → ℝ) (y : V → ℝ) :
    GRID0.fieldLaplacian f y = ∑ i, GRID0.fieldHessian f y i i :=
  rfl

theorem continuous_fieldLaplacian {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (GRID0.fieldLaplacian f) := by
  rw [show GRID0.fieldLaplacian f = fun y ↦ ∑ i, GRID0.fieldHessian f y i i from
    funext (fieldLaplacian_eq_sum f)]
  exact continuous_finsetSum _ fun i _ ↦ continuous_fieldHessian hf i i

theorem fieldLaplacian_bound {f : (V → ℝ) → ℝ} {C : ℝ}
    (hH : ∀ y i j, |GRID0.fieldHessian f y i j| ≤ C * Real.exp (C * ‖y‖)) (y : V → ℝ) :
    |GRID0.fieldLaplacian f y| ≤ ((Fintype.card V : ℝ) * C) * Real.exp (C * ‖y‖) := by
  rw [fieldLaplacian_eq_sum]
  calc |∑ i, GRID0.fieldHessian f y i i|
      ≤ ∑ i, |GRID0.fieldHessian f y i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, C * Real.exp (C * ‖y‖) := Finset.sum_le_sum fun i _ ↦ hH y i i
    _ = ((Fintype.card V : ℝ) * C) * Real.exp (C * ‖y‖) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem norm_shift_le (x z : V → ℝ) (t : ℝ) :
    ‖(fun i ↦ x i + t * z i)‖ ≤ ‖x‖ + |t| * ‖z‖ := by
  have hfun : (fun i ↦ x i + t * z i) = x + t • z := by
    funext i
    simp
  rw [hfun]
  calc ‖x + t • z‖ ≤ ‖x‖ + ‖t • z‖ := norm_add_le _ _
    _ = ‖x‖ + |t| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]

theorem shift_bound {h : (V → ℝ) → ℝ} {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hb : ∀ y, |h y| ≤ K * Real.exp (C * ‖y‖)) (x z : V → ℝ) {t T : ℝ} (ht : |t| ≤ T) :
    |h (fun i ↦ x i + t * z i)| ≤ (K * Real.exp (C * ‖x‖)) * Real.exp ((C * T) * ‖z‖) := by
  have hnorm : ‖(fun i ↦ x i + t * z i)‖ ≤ ‖x‖ + T * ‖z‖ :=
    (norm_shift_le x z t).trans (by gcongr)
  calc |h (fun i ↦ x i + t * z i)|
      ≤ K * Real.exp (C * ‖(fun i ↦ x i + t * z i)‖) := hb _
    _ ≤ K * Real.exp (C * (‖x‖ + T * ‖z‖)) := by gcongr
    _ = (K * Real.exp (C * ‖x‖)) * Real.exp ((C * T) * ‖z‖) := by
      rw [show C * (‖x‖ + T * ‖z‖) = C * ‖x‖ + (C * T) * ‖z‖ by ring, Real.exp_add]
      ring

theorem integrable_shift {h : (V → ℝ) → ℝ} (hc : Continuous h) {K C : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hb : ∀ y, |h y| ≤ K * Real.exp (C * ‖y‖))
    (hGEM : GaussianExponentialMoment) (x : V → ℝ) (t : ℝ) :
    Integrable (fun z : V → ℝ ↦ h (fun i ↦ x i + t * z i))
      (SpinGlass.standardGaussianVector V) := by
  refine Integrable.mono' ((hGEM V (C * |t|)).const_mul (K * Real.exp (C * ‖x‖))) ?_ ?_
  · have hcont : Continuous fun z : V → ℝ ↦ (fun i ↦ x i + t * z i) :=
      continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
    exact (hc.comp hcont).aestronglyMeasurable
  · exact ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact shift_bound hK hC hb x z le_rfl

theorem continuousAt_gridHeat_zero {h : (V → ℝ) → ℝ} (hc : Continuous h) {K C : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hb : ∀ y, |h y| ≤ K * Real.exp (C * ‖y‖))
    (hGEM : GaussianExponentialMoment) (x : V → ℝ) :
    ContinuousAt (fun v ↦ SpinGlass.gridHeat v h x) 0 := by
  unfold SpinGlass.gridHeat
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), v < 1 := eventually_lt_nhds (by norm_num)
  refine continuousAt_of_dominated
    (F := fun v z ↦ h (fun i ↦ x i + Real.sqrt v * z i))
    (bound := fun z ↦ (K * Real.exp (C * ‖x‖)) * Real.exp ((C * 1) * ‖z‖)) ?_ ?_
    ((hGEM V (C * 1)).const_mul _) ?_
  · exact Eventually.of_forall fun v ↦ by
      have hcont : Continuous fun z : V → ℝ ↦ (fun i ↦ x i + Real.sqrt v * z i) :=
        continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))
      exact (hc.comp hcont).aestronglyMeasurable
  · refine hev.mono fun v hv ↦ ae_of_all _ fun z ↦ ?_
    have hs : |Real.sqrt v| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg v)]
      have := Real.sqrt_le_sqrt hv.le
      rwa [Real.sqrt_one] at this
    rw [Real.norm_eq_abs]
    exact shift_bound hK hC hb x z hs
  · exact ae_of_all _ fun z ↦ by
      have hcont : Continuous fun v : ℝ ↦ (fun i ↦ x i + Real.sqrt v * z i) :=
        continuous_pi fun i ↦ continuous_const.add (Real.continuous_sqrt.mul continuous_const)
      exact (hc.comp hcont).continuousAt

end Helpers

section Main

variable {V : Type} [Fintype V]

theorem hasDerivAt_gridHeat_pos (hGEM : GaussianExponentialMoment)
    (hAmp : HeatAmplitudeDerivative) (hIBP : HeatCoordinateIBP)
    {f : (V → ℝ) → ℝ} (hf : IsHeatTest f) (x : V → ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u ↦ SpinGlass.gridHeat u f x)
      (SpinGlass.gridHeat v (GRID0.fieldLaplacian f) x / 2) v := by
  have hf2 : ContDiff ℝ 2 f := hf.1
  obtain ⟨C, hC, hb⟩ := hf.2
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hamp := hAmp hGEM V f hf x (Real.sqrt v)
  have hint : ∀ i : V, Integrable
      (fun z : V → ℝ ↦ GRID0.fieldHessian f (fun j ↦ x j + Real.sqrt v * z j) i i)
      (SpinGlass.standardGaussianVector V) := fun i ↦
    integrable_shift (h := fun y ↦ GRID0.fieldHessian f y i i) (continuous_fieldHessian hf2 i i)
      hC hC (fun y ↦ (hb y).2.2 i i) hGEM x (Real.sqrt v)
  have hterm : ∀ i : V, (∫ z, z i * GRID0.coordinatePartial f
      (fun j ↦ x j + Real.sqrt v * z j) i ∂SpinGlass.standardGaussianVector V) =
      Real.sqrt v * ∫ z, GRID0.fieldHessian f (fun j ↦ x j + Real.sqrt v * z j) i i
        ∂SpinGlass.standardGaussianVector V :=
    fun i ↦ hIBP hGEM V f hf x (Real.sqrt v) i
  have hsum : (∑ i, ∫ z, z i * GRID0.coordinatePartial f
      (fun j ↦ x j + Real.sqrt v * z j) i ∂SpinGlass.standardGaussianVector V) =
      Real.sqrt v * SpinGlass.gridHeat v (GRID0.fieldLaplacian f) x := by
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
    congr 1
    unfold SpinGlass.gridHeat
    simp only [fieldLaplacian_eq_sum]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hcomp := hamp.comp v (Real.hasDerivAt_sqrt hv.ne')
  have hval : (∑ i, ∫ z, z i * GRID0.coordinatePartial f
      (fun j ↦ x j + Real.sqrt v * z j) i ∂SpinGlass.standardGaussianVector V) *
      (1 / (2 * Real.sqrt v)) =
      SpinGlass.gridHeat v (GRID0.fieldLaplacian f) x / 2 := by
    rw [hsum]
    field_simp
  rw [hval] at hcomp
  exact hcomp

theorem main : SpinGlass.BP.GK.HeatVarianceDerivative := by
  unfold SpinGlass.BP.GK.HeatVarianceDerivative
  intro hGEM hAmp hIBP V _ f hf x ρ hρ
  have hf2 : ContDiff ℝ 2 f := hf.1
  obtain ⟨C, hC, hb⟩ := hf.2
  have hbf : ∀ y, |f y| ≤ C * Real.exp (C * ‖y‖) := fun y ↦ (hb y).1
  have hbL : ∀ y, |GRID0.fieldLaplacian f y| ≤
      ((Fintype.card V : ℝ) * C) * Real.exp (C * ‖y‖) :=
    fieldLaplacian_bound (fun y i j ↦ (hb y).2.2 i j)
  have hKL : 0 ≤ (Fintype.card V : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
  have hIf : ∀ t : ℝ, Integrable (fun z : V → ℝ ↦ f (fun i ↦ x i + t * z i))
      (SpinGlass.standardGaussianVector V) := fun t ↦
    integrable_shift hf2.continuous hC hC hbf hGEM x t
  have hIL : ∀ t : ℝ, Integrable (fun z : V → ℝ ↦
      GRID0.fieldLaplacian f (fun i ↦ x i + t * z i))
      (SpinGlass.standardGaussianVector V) := fun t ↦
    integrable_shift (continuous_fieldLaplacian hf2) hKL hC hbL hGEM x t
  refine ⟨hIf (Real.sqrt ρ), hIL (Real.sqrt ρ), ?_⟩
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · have hcontf : ContinuousAt (fun v ↦ SpinGlass.gridHeat v f x) 0 :=
      continuousAt_gridHeat_zero hf2.continuous hC hC hbf hGEM x
    have hcontL : ContinuousAt (fun v ↦ SpinGlass.gridHeat v (GRID0.fieldLaplacian f) x) 0 :=
      continuousAt_gridHeat_zero (continuous_fieldLaplacian hf2) hKL hC hbL hGEM x
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (f := fun v ↦ SpinGlass.gridHeat v f x)
      (fun u hu ↦ (hasDerivAt_gridHeat_pos hGEM hAmp hIBP hf x hu).differentiableAt
        |>.differentiableWithinAt)
      hcontf.continuousWithinAt self_mem_nhdsWithin ?_
    have hlim := (hcontL.div_const 2).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with u hu
    exact (hasDerivAt_gridHeat_pos hGEM hAmp hIBP hf x hu).deriv.symm
  · exact (hasDerivAt_gridHeat_pos hGEM hAmp hIBP hf x hpos).hasDerivWithinAt

end Main

end

end SpinGlass.W.GK005
