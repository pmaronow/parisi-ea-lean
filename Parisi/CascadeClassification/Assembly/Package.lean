module
public import Parisi.CascadeClassification.Assembly.Graph
public import Parisi.CascadeClassification.Assembly.Events
public import Parisi.CascadeClassification.Assembly.Approximation
public import Parisi.CascadeClassification.Assembly.Selection
public import Parisi.Packages.Interface

public section
namespace Parisi
open CascadeClassification Contracts

theorem cascadeClassificationPackage_of_selection (hs : SelectionStatement)
    (hc : ContinuityStatement) (hr : RepresentationStatement) (ht : SampledStatement) :
    CascadeClassificationPackageStatement := by
  intro hu hd ha hf hw
  have h := hs hu ha hf hw
  exact ⟨h, (hc hw h).1, fun P hP => ⟨orderOf P, hr hw hd h P hP⟩, ht ha h⟩

theorem cascadeClassificationPackage_of_leaves
    (hd : UnitClosedStatement) (hc : CarriedClosedStatement) (ho : ObservablesStatement)
    (hp : PivotSumStatement) (hr : RectangleFormulaStatement) (ht : BalanceTestStatement)
    (hq : QuantileStatement) (hv : LimitEventsStatement) (hm : MatrixGramStatement)
    (hg : LimitGeometryStatement) (he : StepReindexStatement) (hl : LimitPairStatement)
    (hi : ReincludeStatement) : CascadeClassificationPackageStatement := by
  have graph := compactGraph_of_leaves hd hc ho
  have existsAll := existence_of_compactGraph graph finiteWitness_of_samples
  have gg := eventsToGG_of_leaves hp hr ht
  have inv := projectInvariant_of_reindex projection_of_coordinates permutation_of_coordinates
    (limitReindex_of_step he)
  have limits := limitCascade_of_transfers hd blockMaps_of_coordinates projection_of_coordinates
    hm hg inv hv gg hl
  have approx := approximation_of_limit (limitExists_of_quantile hq) limits singleValued_of_gram
  have select := selection_of_unique (uniqueFiber_of_approximation existsAll approx)
  exact cascadeClassificationPackage_of_selection select
    (continuity_of_compact graph selectedGraph_of_unique)
    (representation_of_clip (clip_of_reinclude marginalMaps_of_weak hi)) sampled_of_unique

end Parisi
