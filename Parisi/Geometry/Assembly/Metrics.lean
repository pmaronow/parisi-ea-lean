module
public import Parisi.Geometry.Statements.Metrics
public import Parisi.Geometry.Assembly.Incidence
public import Parisi.Geometry.Assembly.Paths

public section
namespace Parisi

theorem geoIntLaws : GeoIntLawsStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    exact Int.natAbs_eq_zero.trans sub_eq_zero
  · intro a b
    exact (Int.natAbs_neg (a - b)).symm.trans (congrArg Int.natAbs (neg_sub a b))
  · intro a b c
    simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (a - b) (b - c)

theorem geoLiftBound_of_cost (h : GeoLiftCostStatement) : GeoLiftBoundStatement := by
  intro L a b m hm
  rw [h L]
  exact ZMod.natAbs_min_of_le_div_two L.val _ m ((ZMod.coe_valMinAbs _).trans hm)
    (ZMod.natAbs_valMinAbs_le _)

theorem geoCyclicLaws_of_cost (h : GeoLiftCostStatement) : GeoCyclicLawsStatement := by
  intro L
  refine ⟨geoCostZero L, fun _ _ => min_comm _ _, ?_⟩
  intro a b c
  rw [h L, h L, h L]
  have hu := (ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)).trans (Int.natAbs_add_le _ _)
  rwa [sub_add_sub_cancel] at hu

theorem geoCyclicDescent_of_cast (h : GeoLiftCostStatement) (hb : GeoLiftBoundStatement)
    (hl : GeoCyclicLawsStatement) (hi : GeoIntDescentStatement)
    (hs : GeoCastStepStatement) : GeoCyclicDescentStatement := by
  intro L a b hab
  have hm : (a - b).valMinAbs ≠ 0 :=
    mt (ZMod.valMinAbs_eq_zero _).mp (sub_ne_zero.mpr hab)
  obtain ⟨z, hu, hr⟩ := hi (a - b).valMinAbs 0 hm
  change (z - 0).natAbs + 1 = ((a - b).valMinAbs - 0).natAbs at hr
  rw [sub_zero, sub_zero, ← h L a b] at hr
  obtain ⟨c, h₁, h₂⟩ :=
    hs L (hb L) a b _ z (ZMod.coe_valMinAbs _).symm hu hr
  have ht := (hl L).2.2 a c b
  exact ⟨c, by omega, by omega⟩

theorem geoLatticeGraph_of_product (hp : GeoProductGraphStatement)
    (hi : GeoIntDescentStatement) : GeoLatticeGraphStatement :=
  fun d => hp d ℤ (fun a b => (a - b).natAbs) geoIntLaws hi

theorem geoTorusGraph_of_product (hp : GeoProductGraphStatement)
    (hl : GeoCyclicLawsStatement) (hs : GeoCyclicDescentStatement) : GeoTorusGraphStatement :=
  fun d L => hp d (ZMod L.val) (geoCost L) (hl L) (hs L)

theorem geoContraction_of_bound (hb : GeoLiftBoundStatement) : GeoContractionStatement := by
  intro d L x y
  exact Finset.sum_le_sum (fun i _ => hb L _ _ (x i - y i) (Int.cast_sub _ _).symm)

theorem geoDiameter_of_cost (h : GeoLiftCostStatement) : GeoDiameterStatement := by
  intro d L x y
  have ht (i : Axis d) : geoCost L (x i) (y i) ≤ L.val / 2 :=
    (h L _ _).trans_le (ZMod.natAbs_valMinAbs_le _)
  change (∑ i, geoCost L (x i) (y i)) ≤ _
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => ht i)).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem geoTranslation : GeoTranslationStatement := by
  intro d L x y z
  simp only [torusDist, Pi.add_apply, add_sub_add_right_eq_sub]

theorem geoMetrics_of_product (hp : GeoProductGraphStatement) (hi : GeoIntDescentStatement)
    (h : GeoLiftCostStatement) (hs : GeoCastStepStatement)
    (he : GeoSignedPermutationStatement) : GeoMetricsStatement := by
  have hb := geoLiftBound_of_cost h
  have hl := geoCyclicLaws_of_cost h
  have hd := geoCyclicDescent_of_cast h hb hl hi hs
  exact ⟨geoLatticeGraph_of_product hp hi, geoTorusGraph_of_product hp hl hd,
    geoContraction_of_bound hb, geoTranslation, he, geoDiameter_of_cost h⟩

end Parisi
