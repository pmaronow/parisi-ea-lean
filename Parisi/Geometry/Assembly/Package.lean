module
public import Parisi.Geometry.Assembly.Embedding
public import Parisi.Geometry.Assembly.Metrics
public import Parisi.Packages.Interface

public section
namespace Parisi
open Contracts

theorem geometry_of_incidence_metrics_embedding (hi : GeoIncidenceStatement)
    (hm : GeoMetricsStatement) (he : GeoEmbeddingStatement) : GeometryStatement := by
  obtain ⟨_, hd, hb⟩ := hi
  obtain ⟨hl, ht, hc, ha, hp, hu⟩ := hm
  intro d
  refine ⟨hl d, he d, ?_⟩
  intro L
  exact ⟨ht d L, (hb d L).1, hc d L, hd d L, ha d L, hp d L, hu d L, (hb d L).2⟩

theorem geometryPackage_of_leaves
    (hu : GeoUnitFactsStatement)
    (hc : GeoCostOneStatement)
    (hs : GeoOneSupportStatement)
    (hm : GeoMoveCoordinatesStatement)
    (hi : GeoMoveInjectiveStatement)
    (hn : GeoNeighborImageStatement)
    (hb : GeoBondStepStatement)
    (hp : GeoConsStatement)
    (hw : GeoWalkInductionStatement)
    (hx : GeoUpdateUnitStatement)
    (hr : GeoUpdateRemainingStatement)
    (ht : GeoResidueTailStatement)
    (hz : GeoIntDescentStatement)
    (hl : GeoLiftCostStatement)
    (hk : GeoCastStepStatement)
    (he : GeoSignedPermutationStatement) : GeometryPackageStatement :=
  geometry_of_incidence_metrics_embedding
    (geoIncidence_of_leaves hu hc hs hm hi hn hb)
    (geoMetrics_of_product (geoProductGraph_of_leaves hp hw hx hr) hz hl hk he)
    (geoEmbedding_of_tail ht)

end Parisi
