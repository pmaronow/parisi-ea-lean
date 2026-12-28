module
public import Parisi.Geometry.Statements.Incidence

public section
namespace Parisi

theorem geoCostZero : GeoCostZeroStatement := by
  intro L a b
  rw [geoCost, Nat.min_eq_zero_iff, ZMod.val_eq_zero, ZMod.val_eq_zero,
    sub_eq_zero, sub_eq_zero, eq_comm (a := b), or_self]

theorem geoStepIff_of_coordinates (hu : GeoUnitFactsStatement) (hc : GeoCostOneStatement)
    (hs : GeoOneSupportStatement) (hm : GeoMoveCoordinatesStatement) : GeoStepIffStatement := by
  intro d L x y
  change (∑ i, geoCost L (x i) (y i)) = 1 ↔ _
  rw [hs, ← hm d L x y]
  simp only [hc L (hu L).1 (hu L).2.1, geoCostZero L]

theorem geoUniqueStep_of_injective (hu : GeoUnitFactsStatement)
    (hi : GeoMoveInjectiveStatement) (hs : GeoStepIffStatement) : GeoUniqueStepStatement := by
  intro d L x y
  rw [hs d L x y]
  obtain ⟨_, _, h0, hn⟩ := hu L
  exact ⟨fun ⟨s, e⟩ => ⟨s, e, fun t f => hi d L h0 hn x (f.trans e.symm)⟩,
    fun h => h.exists⟩

theorem geoDegree_of_image (hu : GeoUnitFactsStatement) (hi : GeoMoveInjectiveStatement)
    (hn : GeoNeighborImageStatement) (hs : GeoStepIffStatement) : GeoDegreeStatement := by
  intro d L x
  obtain ⟨_, _, h0, hneg⟩ := hu L
  rw [hn d L x]
  constructor
  · rw [Finset.card_image_of_injective _ (hi d L h0 hneg x), Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  · intro y
    rw [hs d L x y]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem geoIncidence_of_steps (hu : GeoUnitFactsStatement) (hi : GeoMoveInjectiveStatement)
    (hb : GeoBondStepStatement) (hq : GeoUniqueStepStatement) (hd : GeoDegreeStatement) :
    GeoIncidenceStatement := by
  refine ⟨hq, hd, ?_⟩
  intro d L
  obtain ⟨_, _, h0, hn⟩ := hu L
  refine ⟨?_, hb d L (hi d L h0 hn)⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem geoIncidence_of_leaves (hu : GeoUnitFactsStatement) (hc : GeoCostOneStatement)
    (hs : GeoOneSupportStatement) (hm : GeoMoveCoordinatesStatement)
    (hi : GeoMoveInjectiveStatement) (hn : GeoNeighborImageStatement)
    (hb : GeoBondStepStatement) : GeoIncidenceStatement := by
  have h := geoStepIff_of_coordinates hu hc hs hm
  exact geoIncidence_of_steps hu hi hb (geoUniqueStep_of_injective hu hi h)
    (geoDegree_of_image hu hi hn h)

end Parisi
