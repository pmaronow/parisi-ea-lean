module
public import Parisi.PinnedPairing.Statements.Summation
public import Parisi.PinnedPairing.Assembly.Expectations
public import Parisi.PinnedPairing.Assembly.Costs

public section
namespace Parisi
open Spatial

theorem ppSummation_of_interpolation (slots : ppSlotCostStatement)
    (series : ppSeriesStatement) (decay : ppDecayStatement) (floorPow : ppFloorPowerStatement)
    (interp : ppInterpolateStatement) (sumBound : ppSumBoundStatement)
    (absorb : ppAbsorbStatement) : ppSummationStatement := by
  intro d L p i B m n v R A C C₀ E D X U hc he ext hx geo good law facts hu bound first
  have hx' : 0 < X :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.property) _) hx
  obtain ⟨hδ, hδ', hpow⟩ := floorPow d m X ext.1.2.1 hx
  have hdec := decay p i B C₀ D (ppLarge A C) m n U hc good facts hu bound
  let P := fun k => ppPoly (ppLarge A C) m k *
    Real.rpow (pinWeight C₀ B.card (ppLarge A C) m n k) (ppDelta m)
  have hterm : ∀ k, |ppTerm p i B n U k| ≤ ppLoss d m E X * P k := by
    intro k
    exact interp d m E X _ _ _ he hx' (slots d A m B.card n v R k C ext).2
      (ppWeight_of_pos C₀ _ _ _ _ _ hc) hδ hδ' hpow (first k) (hdec k)
  have hs : Summable (fun k => bin n k * P k) ∧
      (∑' k, bin n k * P k) ≤ budget d D m := by
    simpa only [P, ppPoly, ppDelta, mul_assoc] using facts.2.2
  have hk : 0 ≤ ppLoss d m E X :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.exp_pos _).le) hx'.le
  exact (sumBound n _ P _ _ _ hk (series p i B C₀ n U geo law ext.1.2.2.1 hu)
    hs.1 hs.2 hterm).trans (absorb d A m B.card n E D X ext.1 he hx'.le)

theorem ppTrialBound_of_summation (weights : ppWeightsStatement) (signs : ppSignsStatement)
    (first : ppFirstBoundStatement) (sum : ppSummationStatement) (splitCost : ppSplitStatement) :
    ppTrialBoundStatement := by
  intro d L p i B m n v R j A C H C₀ D U hc hh h₀ hd geo good spec momentsOK highOK
    iter ext hm width rank law facts trial
  have he : 0 ≤ ppExponent A C H := by unfold ppExponent; positivity
  have ht : 0 < ppTotal A (ppExponent A C H) D := by unfold ppTotal; positivity
  have hk := first p i B m n v R j A C H U hc hh geo spec momentsOK highOK iter ext
    hm width rank trial.2.2
  have hs := sum p i B m n v R A C C₀ _ D _ U h₀ he ext
    (ppBase_of_signs weights signs p i m j spec) geo good law facts trial.1 trial.2.1 hk
  exact hs.trans (splitCost d m _ (w d j) (g p d L i) hm.1 ht)

end Parisi
