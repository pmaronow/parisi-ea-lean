module
public import Parisi.Susceptibility.Statements.Lattice

@[expose] public section
open Filter
namespace Parisi

theorem chiCubeMass_of_range_growth (hrange : chiCubeRangeStatement)
    (hgrowth : chiPowerBudgetStatement) (hmass : chiScaledMassStatement) :
    chiCubeMassStatement := by
  intro hg hs a c ha hc
  filter_upwards [hrange hg hs a ha, hgrowth 2 c 1 one_lt_two hc] with d hd hbig
  have hpos : 0 < scale d a := Real.exp_pos _
  exact ⟨hmass d.val _ _ _ c hpos.le (Nat.le_ceil _) hd.2.1 hc.le hbig, hd.2.2⟩

theorem chiLatticeFloor_of_series (hseries : chiSeriesFloorStatement) :
    chiLatticeFloorStatement := by
  intro p b d hv hpair P S hnear
  refine hseries _ S (corrSq (infinite P) 0) (variance p/6) (by positivity) ?_
  intro z hz
  have herr := (abs_le.mp (hpair P 0 z (hnear z hz)).2).1
  linarith only [herr]

theorem chiLattice_of_mass_floor (hmass : chiCubeMassStatement)
    (hfloor : chiLatticeFloorStatement) : chiLatticeStatement := by
  intro hg hs p a ha hv
  filter_upwards [hmass hg hs a (variance p/6) ha (by positivity)] with d hd
  intro hpair P
  exact (ENNReal.ofReal_le_ofReal hd.1).trans
    (hfloor p (a+1) d hv hpair P (chiPuncturedCube d ⌈scale d a⌉₊) hd.2)

end Parisi
