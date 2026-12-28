-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements

@[expose] public section

namespace SpinGlass.W.GK006

open Filter MeasureTheory Set Topology

theorem main : SpinGlass.BP.GK.RelativeIntegralDerivative := by
  intro Ω E F _ _ _ _ _ _ μ s hs f df B hB hint hderiv x hx
  have hxint := hint x hx
  have hBnonneg : ∀ z, 0 ≤ B z := fun z =>
    le_trans (norm_nonneg _) ((hderiv x hx z).2)

  have hlin : ∀ y : E, ∫ z, df x z (y - x) ∂μ = (∫ z, df x z ∂μ) (y - x) := fun y =>
    (ContinuousLinearMap.apply ℝ F (y - x)).integral_comp_comm hxint.2

  have hmvt : ∀ z, ∀ y ∈ s, ‖f y z - f x z‖ ≤ B z * ‖y - x‖ := fun z y hy =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => f w z) (f' := fun w => df w z) (C := B z)
      (fun w hw => (hderiv w hw z).1) (fun w hw => (hderiv w hw z).2) hs hx hy

  have hbound : ∀ z, ∀ y ∈ s,
      ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖ ≤ 2 * B z := by
    intro z y hy
    have h1 := hmvt z y hy
    have h2 : ‖df x z (y - x)‖ ≤ B z * ‖y - x‖ :=
      le_trans ((df x z).le_opNorm _)
        (mul_le_mul_of_nonneg_right (hderiv x hx z).2 (norm_nonneg _))
    have h3 : ‖f y z - f x z - df x z (y - x)‖ ≤ 2 * B z * ‖y - x‖ := by
      calc ‖f y z - f x z - df x z (y - x)‖
          ≤ ‖f y z - f x z‖ + ‖df x z (y - x)‖ := norm_sub_le _ _
        _ ≤ B z * ‖y - x‖ + B z * ‖y - x‖ := add_le_add h1 h2
        _ = 2 * B z * ‖y - x‖ := by ring
    by_cases hyx : y = x
    · subst hyx
      simp only [sub_self, norm_zero, inv_zero, zero_mul, map_zero]
      exact mul_nonneg zero_le_two (hBnonneg z)
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      calc ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖
          ≤ ‖y - x‖⁻¹ * (2 * B z * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (norm_nonneg _))
        _ = 2 * B z := by field_simp

  have hmeas : ∀ y ∈ s, AEStronglyMeasurable
      (fun z => ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖) μ := by
    intro y hy
    have h1 : AEStronglyMeasurable (fun z => df x z (y - x)) μ :=
      (ContinuousLinearMap.apply ℝ F (y - x)).continuous.comp_aestronglyMeasurable
        hxint.2.aestronglyMeasurable
    exact (((hint y hy).1.aestronglyMeasurable.sub hxint.1.aestronglyMeasurable).sub h1).norm.const_mul _

  have hlim : ∀ z, Tendsto
      (fun y => ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖) (𝓝[s] x) (𝓝 0) :=
    fun z => hasFDerivWithinAt_iff_tendsto.mp (hderiv x hx z).1

  have hdct : Tendsto
      (fun y => ∫ z, ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖ ∂μ) (𝓝[s] x) (𝓝 0) := by
    have hlim' := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[s] x)
      (F := fun y z => ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖)
      (f := fun _ => (0 : ℝ)) (fun z => 2 * B z)
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hmeas y hy)
      (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine Filter.Eventually.of_forall (fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
        exact hbound z y hy)
      (hB.const_mul 2)
      (Filter.Eventually.of_forall (fun z => hlim z))
    simpa [integral_zero] using hlim'

  have hmain : Tendsto
      (fun y => ‖y - x‖⁻¹ * ‖(∫ z, f y z ∂μ) - (∫ z, f x z ∂μ) - (∫ z, df x z ∂μ) (y - x)‖)
      (𝓝[s] x) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hdct
    · exact Filter.Eventually.of_forall (fun y => by positivity)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hi1 : Integrable (fun z => f y z - f x z) μ := (hint y hy).1.sub hxint.1
      have hi2 : Integrable (fun z => df x z (y - x)) μ :=
        (ContinuousLinearMap.apply ℝ F (y - x)).integrable_comp hxint.2
      have e : (∫ z, f y z ∂μ) - (∫ z, f x z ∂μ) - (∫ z, df x z ∂μ) (y - x)
          = ∫ z, (f y z - f x z - df x z (y - x)) ∂μ := by
        rw [integral_sub hi1 hi2, integral_sub (hint y hy).1 hxint.1, hlin y]
      rw [e]
      calc ‖y - x‖⁻¹ * ‖∫ z, (f y z - f x z - df x z (y - x)) ∂μ‖
          ≤ ‖y - x‖⁻¹ * ∫ z, ‖f y z - f x z - df x z (y - x)‖ ∂μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (inv_nonneg.mpr (norm_nonneg _))
        _ = ∫ z, ‖y - x‖⁻¹ * ‖f y z - f x z - df x z (y - x)‖ ∂μ := by
            rw [integral_const_mul]
  exact hasFDerivWithinAt_iff_tendsto.mpr hmain

end SpinGlass.W.GK006
