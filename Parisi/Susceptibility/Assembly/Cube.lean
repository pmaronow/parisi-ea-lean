module
public import Parisi.Susceptibility.Statements.Cube

@[expose] public section
open Filter
namespace Parisi

theorem chiCubeLower_of_card (hcard : chiCubeCardStatement) : chiCubeLowerStatement := by
  intro d r
  rw [hcard d r]
  exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d.property.ne')

theorem chiCubeRange_of_bounds (hcard : chiCubeCardStatement)
    (hlower : chiCubeLowerStatement) (hdist : chiCubeDistanceStatement)
    (hnear : chiNearStatement) : chiCubeRangeStatement := by
  intro hg hs a ha
  filter_upwards [(hs.2 a ha).2.2.1] with d hd
  let r := ⌈scale d a⌉₊
  refine ⟨hcard d r, hlower d r, ?_⟩
  intro z hz
  obtain ⟨hne, hle⟩ := hdist d r z hz
  exact hnear _ latticeDist (hg d).1 d r _ hd.2.2 0 z hne hle

end Parisi
