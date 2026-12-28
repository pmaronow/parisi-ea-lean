-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.ADAPT.Statements

@[expose] public section

namespace SpinGlass.W.ADAPT004

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem main : SpinGlass.BP.ADAPT.ShiftedColeHopfStep := by
  intro a v f ha hf hm x
  rcases eq_or_lt_of_le ha with rfl | hpos
  ·
    have h0 : ∀ g : ℝ → ℝ, SpinGlass.scalarGaussianTilt 0 v g x =
        ColeHopfFoundation.ProbabilityTheory.coleHopf 0 v g x := by
      intro g
      rw [ColeHopfFoundation.ProbabilityTheory.coleHopf_zero]
      simp only [SpinGlass.scalarGaussianTilt, lt_irrefl, ite_false, SpinGlass.scalarGaussianAverage]
    have hc : (fun y => Real.log 2 + f y) = (fun y => f y + Real.log 2) :=
      funext fun y => add_comm _ _
    rw [h0, hc, ColeHopfFoundation.ProbabilityTheory.coleHopf_add_const hf hm (Real.log 2) 0 v x,
      add_comm]
  ·
    have hI : 0 < ∫ z, Real.exp (a * f (x + z)) ∂gaussianReal 0 v :=
      ColeHopfFoundation.ProbabilityTheory.integral_exp_mul_comp_add_pos hf hm a v x
    have hk : ∀ z : ℝ, Real.exp (a * (Real.log 2 + f (x + z))) =
        Real.exp (a * Real.log 2) * Real.exp (a * f (x + z)) := fun z => by
      rw [← Real.exp_add, mul_add]
    have ha0 : a ≠ 0 := hpos.ne'
    rw [ColeHopfFoundation.ProbabilityTheory.coleHopf_of_ne ha0 v f x]
    simp only [SpinGlass.scalarGaussianTilt, hpos, ite_true, SpinGlass.scalarGaussianAverage, hk]
    rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hI.ne', Real.log_exp, mul_add,
      ← mul_assoc, inv_mul_cancel₀ ha0, one_mul, one_div]

end SpinGlass.W.ADAPT004
