module
public import Parisi.Geometry.Statements.Incidence

namespace Parisi.Geometry.Proofs

private theorem geoUnit_one_val (L : Parisi.Side) : (1 : ZMod L.val).val = 1 := by
  have : Fact (1 < L.val) := ⟨by have := L.property; omega⟩
  exact ZMod.val_one L.val

private theorem geoUnit_one_ne_zero (L : Parisi.Side) : (1 : ZMod L.val) ≠ 0 := by
  intro h
  have h2 := congrArg ZMod.val h
  rw [geoUnit_one_val L, ZMod.val_zero] at h2
  omega

private theorem geoUnit_neg_one_val (L : Parisi.Side) :
    (-1 : ZMod L.val).val = L.val - 1 := by
  have : NeZero L.val := ⟨by have := L.property; omega⟩
  rw [ZMod.neg_val]
  simp only [geoUnit_one_ne_zero L, geoUnit_one_val L, ↓reduceIte]

private theorem geoUnit_one_ne_neg_one (L : Parisi.Side) : (1 : ZMod L.val) ≠ -1 := by
  intro h
  have h2 := congrArg ZMod.val h
  rw [geoUnit_one_val L, geoUnit_neg_one_val L] at h2
  have := L.property
  omega

public theorem GeoUnitFacts : Parisi.GeoUnitFactsStatement := by
  intro L
  exact ⟨geoUnit_one_val L, geoUnit_neg_one_val L,
    geoUnit_one_ne_zero L, geoUnit_one_ne_neg_one L⟩

end Parisi.Geometry.Proofs
