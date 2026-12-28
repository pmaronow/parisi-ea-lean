module
public import Parisi.Susceptibility.Statements.Torus

@[expose] public section
open Filter
namespace Parisi
open Contracts

theorem chiTorusRange_of_near (hnear : chiNearStatement) : chiTorusRangeStatement := by
  intro hg hs a ha
  filter_upwards [(hs.2 a ha).2.2.1] with d hd
  intro L hL z hz
  obtain ⟨hgraph, _, _, _, _, _, hdiam, _⟩ := (hg d).2.2 L
  have hceil : L.val ≤ ⌈scale d a⌉₊ := Nat.cast_le.mp (hL.trans (Nat.le_ceil _))
  exact hnear _ torusDist hgraph d _ _ hd.2.2 0 z hz
    ((hdiam 0 z).trans (Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans hceil)))

theorem chiTorusBudget_of_size_growth (hsize : chiTorusSizeStatement)
    (hgrowth : chiPowerBudgetStatement) : chiTorusBudgetStatement := by
  intro hg w ε hε
  filter_upwards [hgrowth 3 (ε/2) (1 + |w|) (by norm_num) (half_pos hε)] with d hd
  intro L
  obtain ⟨hcard, hpos, hlower⟩ := hsize d L ((hg d).2.2 L).2.1
  exact ⟨hcard, hpos, hd.trans (mul_le_mul_of_nonneg_right hlower (half_pos hε).le)⟩

theorem chiTorusOrigin_of_correlation : chiTorusOriginStatement := by
  intro hc p d L w
  have h := (hc _ (finite p d L) 0 0).2.2
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_of_nonneg h.1]
  exact h.2

theorem chiDensity_of_range_budget_mean (hrange : chiTorusRangeStatement)
    (hbudget : chiTorusBudgetStatement) (horigin : chiTorusOriginStatement)
    (hmean : chiMeanStatement) : chiDensityStatement := by
  intro hg hs hc p a ha ε hε
  filter_upwards [hrange hg hs a ha, hbudget hg (variance p / 3) ε hε] with d hnear hN
  intro hpair L hL
  obtain ⟨hcard, hpos, hB⟩ := hN L
  exact hmean (Torus d L) 0 (corrSq (finite p d L) 0) _ _ ε _ hcard hpos hε hB
    (horigin hc p d L _) (fun z hz => (hpair L 0 z (hnear L hL z hz)).2)

end Parisi
