-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK003

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ContDiff Classical
open SpinGlass.BP

noncomputable section

variable {V : Type} [Fintype V]

theorem coordinatePartial_eq_fderiv' {f : (V → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (y : V → ℝ) (i : V) :
    GRID0.coordinatePartial f y i = fderiv ℝ f y (Pi.single i 1) := by
  unfold GRID0.coordinatePartial
  have hd : DifferentiableAt ℝ f (Function.update y i (y i)) := by
    rw [Function.update_eq_self]; exact hf y
  have h := hd.hasFDerivAt.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))
  rw [Function.update_eq_self] at h
  exact h.deriv

theorem fderiv_apply_eq_sum {f : (V → ℝ) → ℝ} (hf : Differentiable ℝ f) (y v : V → ℝ) :
    fderiv ℝ f y v = ∑ i, v i * GRID0.coordinatePartial f y i := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : V → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, coordinatePartial_eq_fderiv' hf]

omit [Fintype V] in

theorem hasDerivAt_line (x z : V → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fun i ↦ x i + t * z i) z t := by
  rw [hasDerivAt_pi]
  intro i
  have h := ((hasDerivAt_id t).mul_const (z i)).const_add (x i)
  simpa using h

omit [Fintype V] in
theorem continuous_line (x : V → ℝ) (t : ℝ) :
    Continuous (fun z : V → ℝ ↦ fun i ↦ x i + t * z i) :=
  continuous_pi fun i ↦ continuous_const.add (continuous_const.mul (continuous_apply i))

theorem norm_line_le (x z : V → ℝ) (s : ℝ) :
    ‖(fun i ↦ x i + s * z i)‖ ≤ ‖x‖ + |s| * ‖z‖ := by
  have h : (fun i ↦ x i + s * z i) = x + s • z := by
    funext i
    simp
  rw [h]
  calc ‖x + s • z‖ ≤ ‖x‖ + ‖s • z‖ := norm_add_le _ _
    _ = ‖x‖ + |s| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]

theorem exp_line_le {C : ℝ} (hC : 0 ≤ C) (x z : V → ℝ) {s r : ℝ} (hs : |s| ≤ r) :
    Real.exp (C * ‖(fun i ↦ x i + s * z i)‖) ≤
      Real.exp (C * ‖x‖) * Real.exp (C * r * ‖z‖) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ‖(fun i ↦ x i + s * z i)‖ ≤ ‖x‖ + r * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hs (norm_nonneg z)
    linarith [norm_line_le x z s]
  calc C * ‖(fun i ↦ x i + s * z i)‖ ≤ C * (‖x‖ + r * ‖z‖) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = C * ‖x‖ + C * r * ‖z‖ := by ring

theorem main : SpinGlass.BP.GK.HeatAmplitudeDerivative := by
  intro hMoment V _ f hf x s
  unfold GK.IsHeatTest at hf
  obtain ⟨hC2, C, hC, hbd⟩ := hf
  have hf0 : ∀ y : V → ℝ, |f y| ≤ C * Real.exp (C * ‖y‖) := fun y ↦ (hbd y).1
  have hf1 : ∀ (i : V) (y : V → ℝ), |GRID0.coordinatePartial f y i| ≤
      C * Real.exp (C * ‖y‖) := fun i y ↦ (hbd y).2.1 i
  have hdiff : Differentiable ℝ f := hC2.differentiable (by norm_num)
  have hcont : Continuous f := hC2.continuous
  have hcp_cont : ∀ i : V, Continuous (fun y ↦ GRID0.coordinatePartial f y i) := by
    intro i
    have e : (fun y ↦ GRID0.coordinatePartial f y i) =
        fun y ↦ fderiv ℝ f y (Pi.single i 1) :=
      funext fun y ↦ coordinatePartial_eq_fderiv' hdiff y i
    rw [e]
    exact (hC2.continuous_fderiv (by norm_num)).clm_apply continuous_const

  have hC' : 0 ≤ C := hC
  have hgauss : Integrable (fun z : V → ℝ ↦ Real.exp ((C * (|s| + 1) + 1) * ‖z‖))
      (standardGaussianVector V) := hMoment V (C * (|s| + 1) + 1)
  have hz_le : ∀ (z : V → ℝ) (i : V), |z i| ≤ Real.exp ‖z‖ := by
    intro z i
    have h1 : |z i| ≤ ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm z i
    have h2 := Real.add_one_le_exp ‖z‖
    linarith [norm_nonneg z]
  have hexp_split : ∀ z : V → ℝ, Real.exp (C * (|s| + 1) * ‖z‖) * Real.exp ‖z‖ =
      Real.exp ((C * (|s| + 1) + 1) * ‖z‖) := by
    intro z
    rw [← Real.exp_add]
    congr 1
    ring

  have hline_f : ∀ t : ℝ, |t| ≤ |s| + 1 → ∀ z : V → ℝ,
      |f (fun i ↦ x i + t * z i)| ≤
        C * Real.exp (C * ‖x‖) * Real.exp ((C * (|s| + 1) + 1) * ‖z‖) := by
    intro t ht z
    refine (hf0 _).trans ?_
    have h2 : Real.exp (C * ‖(fun i ↦ x i + t * z i)‖) ≤
        Real.exp (C * ‖x‖) * Real.exp ((C * (|s| + 1) + 1) * ‖z‖) :=
      (exp_line_le hC' x z ht).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z])) (Real.exp_pos _).le)
    exact le_trans (mul_le_mul_of_nonneg_left h2 hC') (le_of_eq (by ring))
  have hline_d : ∀ t : ℝ, |t| ≤ |s| + 1 → ∀ z : V → ℝ, ∀ i : V,
      |z i * GRID0.coordinatePartial f (fun j ↦ x j + t * z j) i| ≤
        C * Real.exp (C * ‖x‖) * Real.exp ((C * (|s| + 1) + 1) * ‖z‖) := by
    intro t ht z i
    rw [abs_mul]
    have h1 := hf1 i (fun j ↦ x j + t * z j)
    have h2 : Real.exp (C * ‖(fun j ↦ x j + t * z j)‖) ≤
        Real.exp (C * ‖x‖) * Real.exp (C * (|s| + 1) * ‖z‖) :=
      exp_line_le hC' x z ht
    calc |z i| * |GRID0.coordinatePartial f (fun j ↦ x j + t * z j) i|
        ≤ Real.exp ‖z‖ * (C * Real.exp (C * ‖(fun j ↦ x j + t * z j)‖)) :=
          mul_le_mul (hz_le z i) h1 (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp ‖z‖ * (C * (Real.exp (C * ‖x‖) * Real.exp (C * (|s| + 1) * ‖z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC') (Real.exp_pos _).le
      _ = C * Real.exp (C * ‖x‖) * Real.exp ((C * (|s| + 1) + 1) * ‖z‖) := by
          rw [← hexp_split z]
          ring
  have hball : ∀ t ∈ Metric.ball s 1, |t| ≤ |s| + 1 := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t s
    linarith

  have hint_f : ∀ t : ℝ, |t| ≤ |s| + 1 →
      Integrable (fun z : V → ℝ ↦ f (fun i ↦ x i + t * z i)) (standardGaussianVector V) := by
    intro t ht
    refine Integrable.mono' ((hgauss.const_mul (C * Real.exp (C * ‖x‖)))) ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact (hcont.comp (continuous_line x t)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hline_f t ht z
  have hint_d : ∀ t : ℝ, |t| ≤ |s| + 1 → ∀ i : V,
      Integrable (fun z : V → ℝ ↦ z i * GRID0.coordinatePartial f (fun j ↦ x j + t * z j) i)
        (standardGaussianVector V) := by
    intro t ht i
    refine Integrable.mono' ((hgauss.const_mul (C * Real.exp (C * ‖x‖)))) ?_
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((continuous_apply i).mul ((hcp_cont i).comp (continuous_line x t))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hline_d t ht z i

  have hderiv : ∀ (z : V → ℝ) (t : ℝ), HasDerivAt (fun t : ℝ ↦ f (fun i ↦ x i + t * z i))
      (∑ i, z i * GRID0.coordinatePartial f (fun j ↦ x j + t * z j) i) t := by
    intro z t
    have h1 := (hdiff (fun j ↦ x j + t * z j)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_line x z t)
    have h2 := fderiv_apply_eq_sum hdiff (fun j ↦ x j + t * z j) z
    rw [← h2]
    exact h1
  have hcont_F' : Continuous (fun z : V → ℝ ↦
      ∑ i, z i * GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).mul ((hcp_cont i).comp (continuous_line x s))
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := standardGaussianVector V)
    (F := fun t z ↦ f (fun i ↦ x i + t * z i))
    (F' := fun t z ↦ ∑ i, z i * GRID0.coordinatePartial f (fun j ↦ x j + t * z j) i)
    (x₀ := s) (s := Metric.ball s 1)
    (bound := fun z ↦ ∑ _i : V, C * Real.exp (C * ‖x‖) * Real.exp ((C * (|s| + 1) + 1) * ‖z‖))
    (Metric.ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun t ↦
      (hcont.comp (continuous_line x t)).aestronglyMeasurable)
    (hint_f s (by linarith))
    hcont_F'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z t ht ↦ by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact hline_d t (hball t ht) z i)
    (integrable_finsetSum _ fun _ _ ↦ hgauss.const_mul _)
    (Filter.Eventually.of_forall fun z t _ ↦ hderiv z t)
  have hsum : (∫ z, ∑ i, z i * GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i
      ∂standardGaussianVector V) =
      ∑ i, ∫ z, z i * GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i
        ∂standardGaussianVector V :=
    integral_finsetSum _ fun i _ ↦ hint_d s (by linarith) i
  have hfinal := hD.2
  rw [← hsum]
  exact hfinal

end

end SpinGlass.W.GK003
