module
public import Parisi.CascadeClassification.Statements.Events

public section
open MeasureTheory
namespace Parisi.CascadeClassification

theorem blockMaps_of_coordinates : BlockMapsStatement := by
  intro n
  have hc (i j : ℕ) : Continuous (fun R : Arr => R i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hb : Continuous (block (C := 1) n) :=
    continuous_pi fun i => continuous_pi fun j => hc i.val j.val
  exact ⟨hb, fun j => ⟨hc 0 j, hb.prodMk (hc 0 j)⟩⟩

theorem balance_of_rectangles (hm : BlockMapsStatement) (hp : PivotSumStatement)
    (hr : RectangleFormulaStatement) : BalanceStatement := by
  intro P h n hn
  obtain ⟨hl, hu, hh⟩ := hr hm P n hn
  apply Measure.ext_prod
  intro A B hA hB
  obtain ⟨ha, hb⟩ := hh A hA B hB
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [ha, hb]
  exact hp n hn (jointMass P n A B) _ (h n hn A hA B hB)

theorem eventsToGG_of_balance (hm : BlockMapsStatement) (hr : RectangleFormulaStatement)
    (hb : BalanceStatement) (ht : BalanceTestStatement) : EventsToGGStatement := by
  intro P h n hn F f
  obtain ⟨hl, hu, _⟩ := hr hm P n hn
  obtain ⟨_, _, h₁, h₂⟩ := ht hm P n hn hl hu F f
  exact h₁.symm.trans (by rw [hb P h n hn]; exact h₂)

theorem eventsToGG_of_leaves (hp : PivotSumStatement) (hr : RectangleFormulaStatement)
    (ht : BalanceTestStatement) : EventsToGGStatement :=
  eventsToGG_of_balance blockMaps_of_coordinates hr
    (balance_of_rectangles blockMaps_of_coordinates hp hr) ht

end Parisi.CascadeClassification
