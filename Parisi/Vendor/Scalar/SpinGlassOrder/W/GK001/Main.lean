-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK001

open MeasureTheory

instance standardNormal_isProbabilityMeasure : IsProbabilityMeasure SpinGlass.standardNormal := by
  unfold SpinGlass.standardNormal
  infer_instance

theorem envelope_integrable (C : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (C * t) + Real.exp ((-C) * t)) (SpinGlass.standardNormal) := by
  unfold SpinGlass.standardNormal
  exact (ProbabilityTheory.integrable_exp_mul_gaussianReal C).add
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-C))

theorem exp_norm_le_prod {I : Type} [Fintype I] (C : ℝ) (hC : 0 ≤ C) (z : I → ℝ) :
    Real.exp (C * ‖z‖) ≤ ∏ i, (Real.exp (C * z i) + Real.exp ((-C) * z i)) := by
  have hnorm : ‖z‖ ≤ ∑ i, |z i| := by
    refine (pi_norm_le_iff_of_nonneg (x := z) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i))).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j ↦ |z j|) (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
  calc Real.exp (C * ‖z‖)
      ≤ Real.exp (C * ∑ i, |z i|) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnorm hC)
    _ = ∏ i, Real.exp (C * |z i|) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ i, (Real.exp (C * z i) + Real.exp ((-C) * z i)) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact (Real.exp_pos _).le
        · intro i _
          have hp₁ : 0 < Real.exp (C * z i) := Real.exp_pos _
          have hp₂ : 0 < Real.exp ((-C) * z i) := Real.exp_pos _
          rcases abs_choice (z i) with h | h
          · rw [h]
            linarith
          · rw [h]
            have e : C * -z i = (-C) * z i := by ring
            rw [e]
            linarith

theorem main : SpinGlass.BP.GK.GaussianExponentialMoment := by
  intro V _ A
  set C : ℝ := |A| with hCdef
  have hC : 0 ≤ C := abs_nonneg A
  have hprod : Integrable
      (fun z : V → ℝ ↦ ∏ i, (Real.exp (C * z i) + Real.exp ((-C) * z i)))
      (SpinGlass.standardGaussianVector V) := by
    unfold SpinGlass.standardGaussianVector
    exact Integrable.fintype_prod fun _ ↦ envelope_integrable C
  refine Integrable.mono' hprod ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hle : A * ‖z‖ ≤ C * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg z)
    exact (Real.exp_le_exp.2 hle).trans (exp_norm_le_prod C hC z)

end SpinGlass.W.GK001
