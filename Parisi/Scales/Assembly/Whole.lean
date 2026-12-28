module

public import Parisi.Scales.Statements.Whole
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

public section
open Filter
namespace Parisi

theorem scalesGeometric : scalesGeometricStatement :=
  tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).comp
      tendsto_PNat_val_atTop_atTop)

theorem scalesSideGrowth : scalesSideGrowthStatement := by
  intro N
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by norm_num)).comp
    tendsto_PNat_val_atTop_atTop
  filter_upwards [h.eventually_ge_atTop N] with d hd L
  exact hd.trans (Nat.pow_le_pow_left L.property d.val)

theorem scalesSize_of_sideGrowth (h : scalesSideGrowthStatement) : scalesSizeStatement := by
  intro hg N
  filter_upwards [h N] with d hd L
  change N ≤ (Finset.univ : Finset (Torus d L)).card
  rw [Finset.card_univ, ((hg d).2.2 L).2.1]
  exact hd L

theorem scalesWholeDistances_of_rounding (hr : scalesRoundingStatement)
    (hc : scalesDistanceCastStatement) : scalesWholeDistancesStatement := by
  intro hg a ha
  filter_upwards [hr a ha] with d hd L hL x y
  have hdist := ((hg d).2.2 L).2.2.2.2.2.2.1 x y
  exact (hc d L _ _ hdist hL).trans hd.2.2

theorem scalesWhole_of_size_distances (hs : scalesSizeStatement)
    (hd : scalesWholeDistancesStatement) : scalesWholeStatement := by
  intro hg a ha L hL
  constructor
  · intro N
    filter_upwards [hs hg N] with d hn
    exact fun _ => hn (L d)
  · refine ⟨a + 1, add_pos ha zero_lt_one, ?_⟩
    filter_upwards [hd hg a ha, hL] with d hb hl
    exact fun _ _ x _ y _ => hb (L d) hl x y

end Parisi
