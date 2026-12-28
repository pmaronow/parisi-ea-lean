-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.Scalar.SKMB.Paper.Semigroup
public import Parisi.Vendor.Scalar.SKMB.Paper.DoobKernel
public import Parisi.Vendor.Scalar.SKMB.Paper.Hyperbolic

set_option autoImplicit false

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Paper

theorem heatKernel_neg_neg (v : ℝ≥0) (x y : ℝ) :
    heatKernel v (-x) (-y) = heatKernel v x y := by
  unfold heatKernel gaussianPDFReal
  simp only [sub_zero]
  rw [show (-x - -y) ^ 2 = (x - y) ^ 2 by ring]

theorem kernelAverage_heatKernel_even (v : ℝ≥0) (k : ℝ → ℝ)
    (heven : ∀ y, k (-y) = k y) (x : ℝ) :
    kernelAverage (μ := volume) (heatKernel v) k (-x) =
      kernelAverage (μ := volume) (heatKernel v) k x := by
  unfold kernelAverage
  calc
    _ = ∫ y, heatKernel v (-x) (-y) * k (-y) :=
      (integral_neg_eq_self (fun y => heatKernel v (-x) y * k y) volume).symm
    _ = _ := by simp_rw [heatKernel_neg_neg, heven]

theorem kernelAverage_heatKernel_eq_gaussian_integral
    (v : ℝ≥0) (hv : v ≠ 0) (k : ℝ → ℝ) (x : ℝ) :
    kernelAverage (μ := volume) (heatKernel v) k x = ∫ y, k y ∂gaussianReal x v := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [kernelAverage, heatKernel_eq_gaussianPDFReal, smul_eq_mul]

theorem measurable_kernelAverage_heatKernel (v : ℝ≥0) (k : ℝ → ℝ)
    (hk : Measurable k) :
    Measurable (kernelAverage (μ := volume) (heatKernel v) k) := by
  have hm := ((measurable_heatKernel v).mul (hk.comp measurable_snd)).stronglyMeasurable
  exact hm.integral_prod_right'.measurable

theorem norm_kernelAverage_heatKernel_le
    (v : ℝ≥0) (hv : v ≠ 0) (k : ℝ → ℝ)
    (C : ℝ) (hbound : ∀ y, ‖k y‖ ≤ C) (x : ℝ) :
    ‖kernelAverage (μ := volume) (heatKernel v) k x‖ ≤ C := by
  rw [kernelAverage_heatKernel_eq_gaussian_integral v hv k x]
  simpa using (norm_integral_le_of_norm_le_const
    (μ := gaussianReal x v) (Filter.Eventually.of_forall hbound))

theorem doobOperator_eq_heat (v : ℝ≥0) (hv : v ≠ 0) (ψ : ℝ → ℝ) (x : ℝ) :
    doobOperator v ψ x = Real.exp (-(v : ℝ) / 2) / Real.cosh x *
      kernelAverage (μ := volume) (heatKernel v) (fun y => Real.cosh y * ψ y) x := by
  rw [kernelAverage_heatKernel_eq_gaussian_integral v hv]
  rfl

theorem measurable_doobOperator (v : ℝ≥0) (ψ : ℝ → ℝ) (hψ : Measurable ψ) :
    Measurable (doobOperator v ψ) := by
  by_cases hv : v = 0
  · subst v
    have heq : doobOperator 0 ψ = ψ := funext (doobOperator_zero ψ)
    rw [heq]
    exact hψ
  · have heq : doobOperator v ψ = fun x => Real.exp (-(v : ℝ) / 2) / Real.cosh x *
        kernelAverage (μ := volume) (heatKernel v) (fun y => Real.cosh y * ψ y) x := by
      funext x
      exact doobOperator_eq_heat v hv ψ x
    rw [heq]
    exact (measurable_const.div Real.continuous_cosh.measurable).mul
      (measurable_kernelAverage_heatKernel v _ (Real.continuous_cosh.measurable.mul hψ))

theorem cosh_mul_sech_fourth (y : ℝ) : Real.cosh y * sech y ^ 4 = sech y ^ 3 := by
  unfold sech
  have h : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  field_simp

theorem doobOperator_sech_fourth_eq_heat
    (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    doobOperator v (fun y => sech y ^ 4) x =
      Real.exp (-(v : ℝ) / 2) / Real.cosh x *
        kernelAverage (μ := volume) (heatKernel v) (fun y => sech y ^ 3) x := by
  unfold doobOperator kernelAverage
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, cosh_mul_sech_fourth, heatKernel_eq_gaussianPDFReal]

theorem heatAverage_sech_cube_even (v : ℝ≥0) (x : ℝ) :
    kernelAverage (μ := volume) (heatKernel v) (fun y => sech y ^ 3) (-x) =
      kernelAverage (μ := volume) (heatKernel v) (fun y => sech y ^ 3) x :=
  kernelAverage_heatKernel_even v (fun y => sech y ^ 3) (by intro y; simp) x

theorem heatAverage_sech_cube_measurable (v : ℝ≥0) :
    Measurable (kernelAverage (μ := volume) (heatKernel v) (fun y => sech y ^ 3)) := by
  apply measurable_kernelAverage_heatKernel
  unfold sech
  fun_prop

theorem heatAverage_sech_cube_bound (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    ‖kernelAverage (μ := volume) (heatKernel v) (fun y => sech y ^ 3) x‖ ≤ 1 := by
  apply norm_kernelAverage_heatKernel_le v hv (fun y => sech y ^ 3) 1
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sech_pos y).le 3)]
  exact pow_le_one₀ (sech_pos y).le (sech_le_one y)

end Paper
