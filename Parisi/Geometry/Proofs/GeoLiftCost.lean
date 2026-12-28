module
public import Parisi.Geometry.Statements.Metrics

namespace Parisi.Geometry.Proofs

private theorem min_val_neg_eq (n : ℕ) [NeZero n] (x : ZMod n) :
    min x.val (-x).val = min x.val (n - x.val) := by
  by_cases h : x = 0
  · subst h
    simp
  · rw [ZMod.neg_val]
    simp [h]

public theorem GeoLiftCost : Parisi.GeoLiftCostStatement := by
  intro L a b
  rw [Parisi.geoCost, ← neg_sub a b, ZMod.valMinAbs_natAbs_eq_min, min_val_neg_eq]

end Parisi.Geometry.Proofs
