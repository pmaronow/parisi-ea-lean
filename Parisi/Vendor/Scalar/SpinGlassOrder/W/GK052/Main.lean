-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK052

open SpinGlass.BP.GRID0 SpinGlass.BP.GK MeasureTheory Set Filter
open scoped BigOperators Classical ContDiff Topology

noncomputable section

section Finite

variable {V : Type} [Fintype V]

lemma clm_eq_sum {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (L : (V → ℝ) →L[ℝ] M)
    (v : V → ℝ) : L v = ∑ i, v i • L (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : V → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

lemma coordinatePartial_eq_fderiv {g : (V → ℝ) → ℝ} {y : V → ℝ}
    (hg : DifferentiableAt ℝ g y) (i : V) :
    coordinatePartial g y i = fderiv ℝ g y (Pi.single i 1) := by
  unfold coordinatePartial
  have hg' : HasFDerivAt g (fderiv ℝ g y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact hg.hasFDerivAt
  have h2 := hg'.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))
  exact h2.deriv

lemma fderiv_eq_sum {g : (V → ℝ) → ℝ} {y : V → ℝ} (hg : DifferentiableAt ℝ g y) (v : V → ℝ) :
    fderiv ℝ g y v = ∑ i, v i * coordinatePartial g y i := by
  rw [clm_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinatePartial_eq_fderiv hg i, smul_eq_mul]

lemma sum_abs_le {ι : Type} [Fintype ι] (c : ι → ℝ) (B : ℝ) (h : ∀ i, |c i| ≤ B) :
    ∑ i, |c i| ≤ (Fintype.card ι : ℝ) * B := by
  calc ∑ i, |c i| ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card ι : ℝ) * B := by simp

lemma norm_fderiv_le {g : (V → ℝ) → ℝ} {y : V → ℝ} (hg : DifferentiableAt ℝ g y) :
    ‖fderiv ℝ g y‖ ≤ ∑ i, |coordinatePartial g y i| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
  intro v
  rw [fderiv_eq_sum hg v, Real.norm_eq_abs]
  calc |∑ i, v i * coordinatePartial g y i|
      ≤ ∑ i, |v i * coordinatePartial g y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v‖ * |coordinatePartial g y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (∑ i, |coordinatePartial g y i|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

lemma fieldHessian_eq {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (y : V → ℝ) (i j : V) :
    SpinGlass.BP.GRID0.fieldHessian f y i j = fderiv ℝ (fderiv ℝ f) y (Pi.single j 1) (Pi.single i 1) := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdiff : ∀ z, DifferentiableAt ℝ f z := fun z => hf.differentiable (by norm_num) z
  have hfi : (fun z => coordinatePartial f z i) = fun z => fderiv ℝ f z (Pi.single i 1) :=
    funext fun z => coordinatePartial_eq_fderiv (hdiff z) i
  have hD : DifferentiableAt ℝ (fun z => fderiv ℝ f z (Pi.single i 1)) y :=
    (hd1.differentiable (by norm_num) y).clm_apply (differentiableAt_const _)
  show coordinatePartial (fun z => coordinatePartial f z i) y j = _
  rw [hfi, coordinatePartial_eq_fderiv hD j]
  have h := ((hd1.differentiable (by norm_num) y).hasFDerivAt.clm_apply
    (hasFDerivAt_const (Pi.single i 1 : V → ℝ) y)).fderiv
  rw [h]
  simp

lemma fderiv_fderiv_eq_sum {f : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (y v w : V → ℝ) :
    fderiv ℝ (fderiv ℝ f) y v w = ∑ i, ∑ j, v i * w j * (SpinGlass.BP.GRID0.fieldHessian f y) j i := by
  rw [clm_eq_sum (fderiv ℝ (fderiv ℝ f) y) v]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [clm_eq_sum (fderiv ℝ (fderiv ℝ f) y (Pi.single i 1)) w]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fieldHessian_eq hf, smul_eq_mul]
  ring

lemma bilin_abs_le {c : V → V → ℝ} (v w : V → ℝ) :
    |∑ i, ∑ j, v i * w j * c j i| ≤ ‖v‖ * ‖w‖ * ∑ i, ∑ j, |c j i| := by
  calc |∑ i, ∑ j, v i * w j * c j i| ≤ ∑ i, |∑ j, v i * w j * c j i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |v i * w j * c j i| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, ‖v‖ * ‖w‖ * |c j i| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
        have h2 : |w j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
        exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) le_rfl
          (abs_nonneg _) (by positivity)
    _ = ‖v‖ * ‖w‖ * ∑ i, ∑ j, |c j i| := by simp only [Finset.mul_sum]

lemma heat_bounds {f : (V → ℝ) → ℝ} (hf : IsHeatTest f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y, |f y| ≤ M * Real.exp (M * ‖y‖)) ∧
      (∀ y, ‖fderiv ℝ f y‖ ≤ M * Real.exp (M * ‖y‖)) ∧
      (∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M * Real.exp (M * ‖y‖)) ∧
      (∀ i j y, |SpinGlass.BP.GRID0.fieldHessian f y i j| ≤ M * Real.exp (M * ‖y‖)) := by
  unfold IsHeatTest at hf
  obtain ⟨hC2, C, hC0, hC⟩ := hf
  have hN0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ((Fintype.card V : ℝ) + 1) ^ 2 * (C + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hsq1 : (1 : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ 2 := by nlinarith
  have hsqN : (Fintype.card V : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ 2 := by nlinarith
  have hsqNN : (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤ ((Fintype.card V : ℝ) + 1) ^ 2 := by nlinarith
  have hC1 : (0 : ℝ) ≤ C + 1 := by linarith
  have hCM : C ≤ M := by
    rw [hMdef]; nlinarith [mul_le_mul_of_nonneg_right hsq1 hC1]
  have hNCM : (Fintype.card V : ℝ) * C ≤ M := by
    rw [hMdef]
    nlinarith [mul_le_mul_of_nonneg_right hsqN hC1, mul_le_mul_of_nonneg_left (show C ≤ C + 1 by linarith) hN0]
  have hNNCM : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * C) ≤ M := by
    rw [hMdef]
    nlinarith [mul_le_mul_of_nonneg_right hsqNN hC1, mul_le_mul_of_nonneg_left (show C ≤ C + 1 by linarith) (mul_nonneg hN0 hN0)]
  have hE : ∀ y : V → ℝ, Real.exp (C * ‖y‖) ≤ Real.exp (M * ‖y‖) := fun y =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCM (norm_nonneg _))
  refine ⟨M, hM0, fun y => ?_, fun y => ?_, fun y => ?_, fun i j y => ?_⟩
  · have h := (hC y).1
    calc |f y| ≤ C * Real.exp (C * ‖y‖) := h
      _ ≤ M * Real.exp (M * ‖y‖) := mul_le_mul hCM (hE y) (by positivity) hM0
  · have hd : DifferentiableAt ℝ f y := hC2.differentiable (by norm_num) y
    have hsum : ∑ i, |SpinGlass.BP.GRID0.coordinatePartial f y i|
        ≤ (Fintype.card V : ℝ) * (C * Real.exp (C * ‖y‖)) :=
      sum_abs_le _ _ fun i => (hC y).2.1 i
    calc ‖fderiv ℝ f y‖ ≤ ∑ i, |SpinGlass.BP.GRID0.coordinatePartial f y i| :=
          norm_fderiv_le hd
      _ ≤ (Fintype.card V : ℝ) * (C * Real.exp (C * ‖y‖)) := hsum
      _ = ((Fintype.card V : ℝ) * C) * Real.exp (C * ‖y‖) := by ring
      _ ≤ M * Real.exp (M * ‖y‖) := mul_le_mul hNCM (hE y) (by positivity) hM0
  · have hK0 : (0 : ℝ) ≤ ∑ i, ∑ j, |(SpinGlass.BP.GRID0.fieldHessian f y) j i| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have hKb : ∑ i, ∑ j, |(SpinGlass.BP.GRID0.fieldHessian f y) j i|
        ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (C * Real.exp (C * ‖y‖))) := by
      calc ∑ i, ∑ j, |(SpinGlass.BP.GRID0.fieldHessian f y) j i|
          ≤ ∑ _i : V, (Fintype.card V : ℝ) * (C * Real.exp (C * ‖y‖)) :=
            Finset.sum_le_sum fun i _ => sum_abs_le _ _ fun j => (hC y).2.2 j i
        _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (C * Real.exp (C * ‖y‖))) := by simp
    have hbil : ∀ v w : V → ℝ, ‖fderiv ℝ (fderiv ℝ f) y v w‖
        ≤ (∑ i, ∑ j, |(SpinGlass.BP.GRID0.fieldHessian f y) j i|) * ‖v‖ * ‖w‖ := by
      intro v w
      rw [fderiv_fderiv_eq_sum hC2 y v w, Real.norm_eq_abs]
      have := bilin_abs_le (c := fun j i => (SpinGlass.BP.GRID0.fieldHessian f y) j i) v w
      calc _ ≤ _ := this
        _ = _ := by ring
    have hD2 : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ ∑ i, ∑ j, |(SpinGlass.BP.GRID0.fieldHessian f y) j i| := by
      apply ContinuousLinearMap.opNorm_le_bound _ hK0
      intro v
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 (norm_nonneg _))
      intro w
      exact hbil v w
    calc ‖fderiv ℝ (fderiv ℝ f) y‖
        ≤ ∑ i, ∑ j, |(SpinGlass.BP.GRID0.fieldHessian f y) j i| := hD2
      _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * (C * Real.exp (C * ‖y‖))) := hKb
      _ = ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * C)) * Real.exp (C * ‖y‖) := by ring
      _ ≤ M * Real.exp (M * ‖y‖) := mul_le_mul hNNCM (hE y) (by positivity) hM0
  · have h := (hC y).2.2 i j
    calc |SpinGlass.BP.GRID0.fieldHessian f y i j| ≤ C * Real.exp (C * ‖y‖) := h
      _ ≤ M * Real.exp (M * ‖y‖) := mul_le_mul hCM (hE y) (by positivity) hM0

lemma fieldShift_norm_le (ρ : ℝ) (x z : V → ℝ) :
    ‖fieldShift ρ x z‖ ≤ ‖x‖ + Real.sqrt ρ * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  unfold fieldShift
  calc ‖x i + Real.sqrt ρ * z i‖ ≤ ‖x i‖ + ‖Real.sqrt ρ * z i‖ := norm_add_le _ _
    _ ≤ ‖x‖ + Real.sqrt ρ * ‖z‖ := by
        rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg ρ)]
        exact add_le_add (norm_le_pi_norm x i)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (Real.sqrt_nonneg ρ))

omit [Fintype V] in
lemma continuous_fieldShift_right (ρ : ℝ) (x : V → ℝ) :
    Continuous fun z : V → ℝ => fieldShift ρ x z :=
  continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))

omit [Fintype V] in
lemma continuous_fieldShift_left (ρ : ℝ) (z : V → ℝ) :
    Continuous fun x : V → ℝ => fieldShift ρ x z :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

lemma pointwise_bound {F : Type} [NormedAddCommGroup F] {h : (V → ℝ) → F} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖h y‖ ≤ M * Real.exp (M * ‖y‖)) (ρ : ℝ) {x : V → ℝ} {R : ℝ} (hR : ‖x‖ ≤ R)
    (z : V → ℝ) :
    ‖h (fieldShift ρ x z)‖ ≤ (M * Real.exp (M * R)) * Real.exp ((M * Real.sqrt ρ) * ‖z‖) := by
  calc ‖h (fieldShift ρ x z)‖ ≤ M * Real.exp (M * ‖fieldShift ρ x z‖) := hb _
    _ ≤ M * Real.exp (M * (R + Real.sqrt ρ * ‖z‖)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hM)) hM
        linarith [fieldShift_norm_le ρ x z]
    _ = (M * Real.exp (M * R)) * Real.exp ((M * Real.sqrt ρ) * ‖z‖) := by
        rw [show M * (R + Real.sqrt ρ * ‖z‖) = M * R + (M * Real.sqrt ρ) * ‖z‖ by ring,
          Real.exp_add]
        ring

lemma integrable_shift {F : Type} [NormedAddCommGroup F] {h : (V → ℝ) → F} {M : ℝ} (hM : 0 ≤ M)
    (hmom : GaussianExponentialMoment) (hc : Continuous h)
    (hb : ∀ y, ‖h y‖ ≤ M * Real.exp (M * ‖y‖)) (ρ : ℝ) (x : V → ℝ) :
    Integrable (fun z => h (fieldShift ρ x z)) (standardGaussianVector V) := by
  refine Integrable.mono' ((hmom V (M * Real.sqrt ρ)).const_mul (M * Real.exp (M * ‖x‖)))
    (hc.comp (continuous_fieldShift_right ρ x)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  exact pointwise_bound hM hb ρ le_rfl z

lemma norm_le_of_mem_ball {x₀ x : V → ℝ} (hx : x ∈ Metric.ball x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  linarith [norm_sub_norm_le x x₀]

lemma hasFDerivAt_heat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : (V → ℝ) → E} {g' : (V → ℝ) → ((V → ℝ) →L[ℝ] E)} {M : ℝ} (hM : 0 ≤ M)
    (hmom : GaussianExponentialMoment) (hgc : Continuous g) (hg'c : Continuous g')
    (hgb : ∀ y, ‖g y‖ ≤ M * Real.exp (M * ‖y‖))
    (hg'b : ∀ y, ‖g' y‖ ≤ M * Real.exp (M * ‖y‖))
    (hd : ∀ y, HasFDerivAt g (g' y) y) (ρ : ℝ) (x₀ : V → ℝ) :
    HasFDerivAt (fun x => ∫ z, g (fieldShift ρ x z) ∂standardGaussianVector V)
      (∫ z, g' (fieldShift ρ x₀ z) ∂standardGaussianVector V) x₀ := by
  have hsh : ∀ (z x : V → ℝ),
      HasFDerivAt (fun x' => fieldShift ρ x' z) (ContinuousLinearMap.id ℝ (V → ℝ)) x :=
    fun z x => (hasFDerivAt_id x).add_const (fun i => Real.sqrt ρ * z i)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => g (fieldShift ρ x z)) (F' := fun x z => g' (fieldShift ρ x z))
    (bound := fun z => (M * Real.exp (M * (‖x₀‖ + 1))) * Real.exp ((M * Real.sqrt ρ) * ‖z‖))
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x =>
      (hgc.comp (continuous_fieldShift_right ρ x)).aestronglyMeasurable
  · exact integrable_shift hM hmom hgc hgb ρ x₀
  · exact (hg'c.comp (continuous_fieldShift_right ρ x₀)).aestronglyMeasurable
  · exact ae_of_all _ fun z x hx => pointwise_bound hM hg'b ρ (norm_le_of_mem_ball hx) z
  · exact (hmom V _).const_mul _
  · exact ae_of_all _ fun z x _ => by
      have h := (hd (fieldShift ρ x z)).comp x (hsh z x)
      rwa [ContinuousLinearMap.comp_id] at h

lemma continuous_heat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g' : (V → ℝ) → ((V → ℝ) →L[ℝ] E)} {M : ℝ} (hM : 0 ≤ M) (hmom : GaussianExponentialMoment)
    (hg'c : Continuous g') (hg'b : ∀ y, ‖g' y‖ ≤ M * Real.exp (M * ‖y‖)) (ρ : ℝ) :
    Continuous fun x => ∫ z, g' (fieldShift ρ x z) ∂standardGaussianVector V := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_dominated (F := fun x z => g' (fieldShift ρ x z))
    (bound := fun z => (M * Real.exp (M * (‖x₀‖ + 1))) * Real.exp ((M * Real.sqrt ρ) * ‖z‖))
    ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x =>
      (hg'c.comp (continuous_fieldShift_right ρ x)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    exact ae_of_all _ fun z => pointwise_bound hM hg'b ρ (norm_le_of_mem_ball hx) z
  · exact (hmom V _).const_mul _
  · exact ae_of_all _ fun z => (hg'c.comp (continuous_fieldShift_left ρ z)).continuousAt

theorem main : SpinGlass.BP.GK.HeatSpatialLaplacian := by
  unfold SpinGlass.BP.GK.HeatSpatialLaplacian
  intro hmom V iV f hf ρ hρ
  obtain ⟨M, hM0, hfb, hDfb, hD2b, hHb⟩ := heat_bounds hf
  have hf2 : ContDiff ℝ 2 f := by
    have h := hf
    unfold IsHeatTest at h
    exact h.1
  set G : (V → ℝ) → ℝ := fun x => ∫ z, f (fieldShift ρ x z) ∂standardGaussianVector V with hGdef
  have hDf2 : ContDiff ℝ 1 (fderiv ℝ f) := hf2.fderiv_right (by norm_num)
  have hDfc : Continuous (fderiv ℝ f) := hf2.continuous_fderiv (by norm_num)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) := hDf2.continuous_fderiv (by norm_num)
  have hD1d : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y =>
    (hDf2.differentiable (by norm_num) y).hasFDerivAt
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ f y) y := fun y =>
    (hf2.differentiable (by norm_num) y).hasFDerivAt
  have hG : ∀ y, HasFDerivAt G (∫ z, fderiv ℝ f (fieldShift ρ y z) ∂standardGaussianVector V) y :=
    fun y => hasFDerivAt_heat (g' := fderiv ℝ f) hM0 hmom hf2.continuous hDfc
      (fun y => by rw [Real.norm_eq_abs]; exact hfb y) hDfb hfd ρ y
  have hA : ∀ y, HasFDerivAt (fun x => ∫ z, fderiv ℝ f (fieldShift ρ x z) ∂standardGaussianVector V)
      (∫ z, fderiv ℝ (fderiv ℝ f) (fieldShift ρ y z) ∂standardGaussianVector V) y :=
    fun y => hasFDerivAt_heat (g := fderiv ℝ f) (g' := fderiv ℝ (fderiv ℝ f)) hM0 hmom hDfc hD2c
      hDfb hD2b hD1d ρ y
  have hAc : Continuous fun x => ∫ z, fderiv ℝ (fderiv ℝ f) (fieldShift ρ x z)
      ∂standardGaussianVector V :=
    continuous_heat hM0 hmom hD2c hD2b ρ
  have hfderivG : fderiv ℝ G = fun x => ∫ z, fderiv ℝ f (fieldShift ρ x z) ∂standardGaussianVector V :=
    funext fun y => (hG y).fderiv
  have hfderivA : fderiv ℝ (fun x => ∫ z, fderiv ℝ f (fieldShift ρ x z) ∂standardGaussianVector V)
      = fun x => ∫ z, fderiv ℝ (fderiv ℝ f) (fieldShift ρ x z) ∂standardGaussianVector V :=
    funext fun y => (hA y).fderiv
  have hCD : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hG y).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [hfderivG, contDiff_one_iff_fderiv]
    exact ⟨fun y => (hA y).differentiableAt, by rw [hfderivA]; exact hAc⟩
  have hHc : ∀ i : V, Continuous fun y => SpinGlass.BP.GRID0.fieldHessian f y i i := by
    intro i
    have hfun : (fun y => SpinGlass.BP.GRID0.fieldHessian f y i i)
        = fun y => fderiv ℝ (fderiv ℝ f) y (Pi.single i 1) (Pi.single i 1) :=
      funext fun y => fieldHessian_eq hf2 y i i
    rw [hfun]
    exact (hD2c.clm_apply continuous_const).clm_apply continuous_const
  have hD2int : ∀ (x : V → ℝ) (v : V → ℝ),
      Integrable (fun z => fderiv ℝ (fderiv ℝ f) (fieldShift ρ x z) v) (standardGaussianVector V) :=
    fun x v => by
      refine Integrable.mono' (((hmom V (M * Real.sqrt ρ)).const_mul (M * Real.exp (M * ‖x‖))).const_mul ‖v‖)
        ((hD2c.comp (continuous_fieldShift_right ρ x)).clm_apply continuous_const).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      calc ‖fderiv ℝ (fderiv ℝ f) (fieldShift ρ x z) v‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) (fieldShift ρ x z)‖ * ‖v‖ :=
            (fderiv ℝ (fderiv ℝ f) (fieldShift ρ x z)).le_opNorm v
        _ ≤ ((M * Real.exp (M * ‖x‖)) * Real.exp ((M * Real.sqrt ρ) * ‖z‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (pointwise_bound (h := fderiv ℝ (fderiv ℝ f)) hM0 hD2b ρ (le_refl ‖x‖) z) (norm_nonneg _)
        _ = ‖v‖ * ((M * Real.exp (M * ‖x‖)) * Real.exp ((M * Real.sqrt ρ) * ‖z‖)) := by ring
  have hkey : ∀ (x : V → ℝ) (i : V), SpinGlass.BP.GRID0.fieldHessian G x i i
      = ∫ z, SpinGlass.BP.GRID0.fieldHessian f (fieldShift ρ x z) i i ∂standardGaussianVector V := by
    intro x i
    have hfun : (fun y => coordinatePartial G y i)
        = fun y => (∫ z, fderiv ℝ f (fieldShift ρ y z) ∂standardGaussianVector V) (Pi.single i 1) :=
      funext fun y => by rw [coordinatePartial_eq_fderiv (hG y).differentiableAt i, (hG y).fderiv]
    show coordinatePartial (fun y => coordinatePartial G y i) x i = _
    rw [hfun]
    have hdiff : DifferentiableAt ℝ
        (fun y => (∫ z, fderiv ℝ f (fieldShift ρ y z) ∂standardGaussianVector V) (Pi.single i 1)) x :=
      (hA x).differentiableAt.clm_apply (differentiableAt_const _)
    rw [coordinatePartial_eq_fderiv hdiff i]
    have h1 := ((hA x).clm_apply (hasFDerivAt_const (Pi.single i 1 : V → ℝ) x)).fderiv
    rw [h1]
    simp only [ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    rw [ContinuousLinearMap.integral_apply (integrable_shift (h := fderiv ℝ (fderiv ℝ f)) hM0 hmom hD2c hD2b ρ x) (Pi.single i 1)]
    rw [ContinuousLinearMap.integral_apply (hD2int x (Pi.single i 1)) (Pi.single i 1)]
    congr 1
    funext z
    rw [fieldHessian_eq hf2]

  have hlap : ∀ x : V → ℝ, SpinGlass.BP.GRID0.fieldLaplacian G x
      = ∫ z, SpinGlass.BP.GRID0.fieldLaplacian f (fieldShift ρ x z) ∂standardGaussianVector V := by
    intro x
    have hint : ∀ i : V, Integrable
        (fun z => SpinGlass.BP.GRID0.fieldHessian f (fieldShift ρ x z) i i) (standardGaussianVector V) :=
      fun i => integrable_shift (h := fun y => SpinGlass.BP.GRID0.fieldHessian f y i i) hM0 hmom
        (hHc i) (fun y => by rw [Real.norm_eq_abs]; exact hHb i i y) ρ x
    show ∑ i, SpinGlass.BP.GRID0.fieldHessian G x i i
      = ∫ z, ∑ i, SpinGlass.BP.GRID0.fieldHessian f (fieldShift ρ x z) i i ∂standardGaussianVector V
    simp only [hkey]
    rw [integral_finsetSum Finset.univ fun i _ => hint i]
  exact ⟨hCD, fun x => hlap x⟩

end Finite

end

end SpinGlass.W.GK052
