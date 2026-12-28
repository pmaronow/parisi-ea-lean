module
public import Parisi.PinSeries.Statements.Growth
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

theorem PsGWeight_of_costs (horder : PsGOrderStatement) (hlog : PsGLogCostStatement)
    (hpin : PsGPinCostStatement) (hroot : PsGRootStatement) : PsGWeightStatement := by
  intro C d A m b n k hC hr
  obtain ⟨hq, hm, he⟩ := horder A m hr.1 hr.2.1
  obtain ⟨h₀, h⟩ := hroot C _ _ b n k _ hC hq hm he
  refine ⟨h₀, h.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))⟩
  rw [add_mul]
  exact add_le_add (hlog C A m hC hr.1 hr.2.1) (hpin C d A m b n hC hr)

theorem PsGSum_of_weight (hbin : PsBinBoundStatement) (hweight : PsGWeightStatement)
    (hpoly : PsGPolynomialStatement) (hexp : PsGExponentsStatement)
    (hprod : PsGProductStatement) (hsquare : PsGSquareStatement) : PsGSumStatement := by
  intro C d A m b n hC hr
  apply hsquare
  intro k
  obtain ⟨hw₀, hw⟩ := hweight C d A m b n k hC hr
  have hB := hbin n k hr.2.2.1
  have hF := hpoly A m k hr.1 hr.2.1
  have he := hexp A m n hr.1 hr.2.1 hr.2.2.2.2.1
  exact hprod _ _ _ _ _ _ _ _ _ (le_add_of_nonneg_right (Nat.cast_nonneg k)) he
    (Nat.cast_nonneg _) hB (by positivity) hF hw₀ hw

theorem PsGUniform_of_sum (hupper : PsGUpperCostStatement) (hsum : PsGSumStatement)
    (hconst : PsGConstantsStatement) (hbudget : PsGBudgetStatement) : PsGUniformStatement := by
  intro C A hC hA
  obtain ⟨M, hM, hbound⟩ := hconst (9 * C * (A:ℝ)^3) ((A:ℝ)^2)
    (10000 * C * (A:ℝ)^2 + 102^2 * C * (A:ℝ)^3)
  obtain ⟨D, hD, hd⟩ := hbudget A M hA hM
  refine ⟨D, hD, ?_⟩
  intro d m b n hr
  obtain ⟨hu, hs⟩ := hbound m hr.2.1
  obtain ⟨hf, ht⟩ := hsum C d A m b n hC hr
  have h := hd d m b n hr
  exact ⟨(hupper C d A m b n hC hr).trans (hu.trans h), hf, ht.trans (hs.trans h)⟩

theorem PsGIndicator_of_order (horder : PsGOrderStatement) : PsGIndicatorStatement := by
  intro horigin p C hdrop hdecay d L i B A m n hr U hU k
  obtain ⟨hs, hzero⟩ := horigin d L
  have h := hdecay d L i B n U hr.2.2.1 hU 0 (unit d L) hs 0 ⟨le_rfl, zero_le_one⟩
    k _ (horder A m hr.1 hr.2.1).1
  simp only [hzero] at h
  have hnonneg : 0 ≤ expect p i ∅ (fun σ => |U σ|) := by
    unfold expect markedAverage
    exact integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
  rw [pinWeight, min_mul_of_nonneg _ _ hnonneg, one_mul]
  exact le_min (hdrop d L i B n U hr.2.2.1 hU k) h

theorem PsGrowth_of_uniform (huniform : PsGUniformStatement)
    (hind : PsGIndicatorStatement) : PsGrowthStatement := by
  intro horigin p C hC hupper hdrop hdecay A hA
  obtain ⟨D, hD, h⟩ := huniform C A hC hA
  refine ⟨D, hD, ?_⟩
  intro d L i B m n hr
  obtain ⟨hu, hs⟩ := h d m B.card n hr
  refine ⟨?_, hind horigin p C hdrop hdecay d L i B A m n hr, hs⟩
  intro U hU hpos
  have hnonneg : 0 ≤ expect p i ∅ U := by
    unfold expect markedAverage
    exact integral_nonneg fun _ => integral_nonneg hpos
  exact (hupper d L i B n U hr.2.2.1 hU hpos).trans (mul_le_mul_of_nonneg_right hu hnonneg)

theorem PsGrowth_of_leaves (hbin : PsBinBoundStatement) (hupper : PsGUpperCostStatement)
    (horder : PsGOrderStatement) (hlog : PsGLogCostStatement) (hpin : PsGPinCostStatement)
    (hroot : PsGRootStatement) (hpoly : PsGPolynomialStatement) (hexp : PsGExponentsStatement)
    (hprod : PsGProductStatement) (hsquare : PsGSquareStatement)
    (hconst : PsGConstantsStatement) (hbudget : PsGBudgetStatement) : PsGrowthStatement :=
  PsGrowth_of_uniform
    (PsGUniform_of_sum hupper
      (PsGSum_of_weight hbin (PsGWeight_of_costs horder hlog hpin hroot)
        hpoly hexp hprod hsquare)
      hconst hbudget)
    (PsGIndicator_of_order horder)

end Parisi
