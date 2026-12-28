-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.WIT.Statements
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup
public import Parisi.Vendor.Scalar.SKMB.Targets.ParisiMassDerivative

@[expose] public section

namespace SpinGlass.W.WIT005

open SpinGlass.BP.WIT
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

noncomputable section

theorem map_affine_gaussianReal (x : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z : ℝ => x + Real.sqrt (v : ℝ) * z) = gaussianReal x v := by
  have h1 : (fun z : ℝ => x + Real.sqrt (v : ℝ) * z) =
      (fun y : ℝ => y + x) ∘ (fun z : ℝ => Real.sqrt (v : ℝ) * z) := by
    funext z
    simp [add_comm]
  rw [h1, ← Measure.map_map (measurable_add_const x) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  congr 1
  · simp
  · apply NNReal.eq
    simp

theorem integral_gaussianReal_eq_affine (x : ℝ) (v : ℝ≥0) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ y, f y ∂gaussianReal x v =
      ∫ z, f (x + Real.sqrt (v : ℝ) * z) ∂gaussianReal 0 1 := by
  have hφ : Measurable (fun z : ℝ => x + Real.sqrt (v : ℝ) * z) :=
    measurable_const.add (measurable_const.mul measurable_id)
  rw [← map_affine_gaussianReal x v, integral_map hφ.aemeasurable hf.aestronglyMeasurable]

theorem measurable_terminal : Measurable terminal := by
  unfold terminal
  exact Real.measurable_log.comp (measurable_const.mul Real.continuous_cosh.measurable)

theorem hasLinearGrowth_terminal : SKMB.SpinGlass.HasLinearGrowth terminal := by
  refine ⟨Real.log 2, 1, Real.log_nonneg (by norm_num), zero_le_one, fun y => ?_⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 := SKMB.SpinGlass.log_cosh_nonneg y
  have h2 := SKMB.SpinGlass.log_cosh_le_abs y
  unfold terminal
  rw [Real.log_mul two_ne_zero (Real.cosh_pos y).ne', abs_of_nonneg (by linarith)]
  linarith

theorem exp_terminal (y : ℝ) : Real.exp (terminal y) = 2 * Real.cosh y := by
  unfold terminal
  exact Real.exp_log (by have := Real.cosh_pos y; positivity)

theorem integral_exp_terminal_one (v : ℝ≥0) (x : ℝ) :
    (∫ z, Real.exp (1 * terminal (x + Real.sqrt (v : ℝ) * z)) ∂gaussianReal 0 1) =
      Real.exp ((v : ℝ) / 2) * (2 * Real.cosh x) := by
  have hcosh : (∫ z, Real.cosh (x + Real.sqrt (v : ℝ) * z) ∂gaussianReal 0 1) =
      Real.exp ((v : ℝ) / 2) * Real.cosh x := by
    rw [← integral_gaussianReal_eq_affine x v Real.cosh Real.continuous_cosh.measurable,
      Paper.integral_cosh_gaussianReal]
  simp only [one_mul, exp_terminal]
  rw [integral_const_mul, hcosh]
  ring

theorem parisiStep_one_terminal (v : ℝ≥0) (x : ℝ) :
    SKMB.SpinGlass.Targets.parisiStep 1 (v : ℝ) terminal x = terminal x + (v : ℝ) / 2 := by
  have hG := integral_exp_terminal_one v x
  unfold SKMB.SpinGlass.Targets.parisiStep
  rw [ite_eq_right one_ne_zero, one_div_one, one_mul, hG, Real.log_mul (Real.exp_pos _).ne'
    (by have := Real.cosh_pos x; positivity), Real.log_exp]
  unfold terminal
  ring

theorem tiltFirstMoment_one_terminal (v : ℝ≥0) (x : ℝ) :
    (∫ z, terminal (x + Real.sqrt (v : ℝ) * z) *
        SKMB.SpinGlass.Targets.tiltWeight 1 (v : ℝ) terminal x z ∂gaussianReal 0 1) =
      Paper.doobOperator v terminal x := by
  have hG := integral_exp_terminal_one v x
  have hintegrand : ∀ z : ℝ,
      terminal (x + Real.sqrt (v : ℝ) * z) *
          SKMB.SpinGlass.Targets.tiltWeight 1 (v : ℝ) terminal x z =
        (2 * (Real.cosh (x + Real.sqrt (v : ℝ) * z) * terminal (x + Real.sqrt (v : ℝ) * z))) /
          (Real.exp ((v : ℝ) / 2) * (2 * Real.cosh x)) := by
    intro z
    unfold SKMB.SpinGlass.Targets.tiltWeight
    rw [ite_eq_right one_ne_zero, ← hG, one_mul, exp_terminal]
    ring
  have hcosh : (∫ z, 2 * (Real.cosh (x + Real.sqrt (v : ℝ) * z) *
        terminal (x + Real.sqrt (v : ℝ) * z)) ∂gaussianReal 0 1) =
      2 * ∫ y, Real.cosh y * terminal y ∂gaussianReal x v := by
    rw [integral_const_mul, integral_gaussianReal_eq_affine x v
      (fun y => Real.cosh y * terminal y)
      (Real.continuous_cosh.measurable.mul measurable_terminal)]
  simp_rw [hintegrand]
  rw [integral_div, hcosh, Paper.doobOperator, neg_div, Real.exp_neg]
  field_simp

theorem hasDerivAt_tilt_one (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (fun m => scalarGaussianTilt m v terminal x)
      (Paper.doobOperator v terminal x - terminal x - (v : ℝ) / 2) 1 := by
  have hD := SKMB.SpinGlass.Targets.hasDerivAt_parisiStep_mass hasLinearGrowth_terminal
    measurable_terminal one_ne_zero (v : ℝ) x
  have hEq : (fun m => scalarGaussianTilt m v terminal x) =ᶠ[𝓝 1]
      (fun m => SKMB.SpinGlass.Targets.parisiStep m (v : ℝ) terminal x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with m hm
    rw [scalarGaussianTilt_eq_standardNormal m v measurable_terminal x, ite_eq_left hm]
    unfold SKMB.SpinGlass.Targets.parisiStep
    rw [ite_eq_right hm.ne', one_div]
    rfl
  have hT := hD.congr_of_eventuallyEq hEq
  convert hT using 1
  rw [tiltFirstMoment_one_terminal, parisiStep_one_terminal]
  ring

theorem main : SpinGlass.BP.WIT.TiltOneMassDerivative := by
  intro d hd x
  have h := hasDerivAt_tilt_one (Real.toNNReal d) x
  rwa [Real.coe_toNNReal d hd.le] at h

end

end SpinGlass.W.WIT005

end
