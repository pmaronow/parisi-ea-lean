module
public import Parisi.PoissonWeights.Statements.Slots

namespace Parisi.PoissonWeights.Proofs

open MeasureTheory Set
open scoped ENNReal
open Parisi.Cascade

private theorem slotTest_badCost_measurable :Measurable Parisi.PoissonWeights.badCost := by
  unfold Parisi.PoissonWeights.badCost
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private theorem slotTest_badCost_nonneg(x : ℝ) : 0 ≤ Parisi.PoissonWeights.badCost x := by
  unfold Parisi.PoissonWeights.badCost
  split_ifs <;> norm_num

private theorem slotTest_test_measurable :
    Measurable fun x : ℝ =>
      ENNReal.ofReal (1 - Real.exp (-Parisi.PoissonWeights.badCost x)) := by
  apply Measurable.ennreal_ofReal
  exact measurable_const.sub
    (Real.continuous_exp.measurable.comp slotTest_badCost_measurable.neg)

private theorem slotTest_density_measurable (a : ℝ) :
    Measurable fun x : ℝ =>
      ENNReal.ofReal (if 0 < x then a * Real.rpow x (-1 - a) else 0) := by
  have hpow : Measurable fun x : ℝ => x ^ (-1 - a) := measurable_id.pow_const (-1 - a)
  apply Measurable.ennreal_ofReal
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.mul hpow) measurable_const

private theorem slotTest_product_zero (a x : ℝ) :
    ENNReal.ofReal (if 0 < x then a * Real.rpow x (-1 - a) else 0) *
      ENNReal.ofReal (1 - Real.exp (-Parisi.PoissonWeights.badCost x)) = 0 := by
  by_cases hx : 0 < x
  · have h1 : Parisi.PoissonWeights.badCost x = 0 := by
      simp [Parisi.PoissonWeights.badCost, hx]
    simp [h1]
  · simp [hx]

public theorem SlotTest : Parisi.PoissonWeights.SlotTestStatement := by
  unfold Parisi.PoissonWeights.SlotTestStatement
  refine ⟨slotTest_badCost_measurable, slotTest_badCost_nonneg, fun a => ?_⟩
  unfold intensity
  rw [lintegral_withDensity_eq_lintegral_mul _ (slotTest_density_measurable a)
    slotTest_test_measurable]
  exact (lintegral_congr fun x => slotTest_product_zero a x).trans lintegral_zero

end Parisi.PoissonWeights.Proofs
