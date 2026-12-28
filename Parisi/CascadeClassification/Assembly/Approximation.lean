module
public import Parisi.CascadeClassification.Statements.Approximation

public section
open MeasureTheory Filter Set Topology
namespace Parisi.CascadeClassification
open Cascade Contracts OAI.IsingPerceptron

theorem projection_of_coordinates : ProjectionStatement :=
  continuous_pi fun i => continuous_pi fun j => continuous_fst.comp (continuous_apply (i,j))

theorem limitExists_of_quantile (hq : QuantileStatement) : LimitExistsStatement := by
  intro ν
  obtain ⟨q, h⟩ := hq ν
  obtain ⟨μ, φ, hm, ht⟩ := jointArrayLaw_subsequence (jointStep q)
  exact ⟨μ, q, h, φ, hm, ht⟩

theorem limitReindex_of_step (hs : StepReindexStatement) : LimitReindexStatement := by
  rintro ν μ ⟨q, hq, φ, _, ht⟩ e
  exact jointArray_limit_reindex ht e (fun k => hs ν q hq (φ k) e)

theorem projectInvariant_of_reindex (hp : ProjectionStatement) (he : PermutationStatement)
    (hr : LimitReindexStatement) : ProjectInvariantStatement := by
  intro ν μ h e
  let u : Arr → Arr := fun R i j => R (e i) (e j)
  have hu : Measurable u := (he e).measurable
  have hm : Measurable project := hp.measurable
  apply Subtype.ext
  change (μ.toMeasure.map project).map u = μ.toMeasure.map project
  calc
    _ = μ.toMeasure.map (u ∘ project) := Measure.map_map hu hm
    _ = μ.toMeasure.map (project ∘ permuteJointArray e) := rfl
    _ = (μ.toMeasure.map (permuteJointArray e)).map project :=
      (Measure.map_map hm (continuous_permuteJointArray e).measurable).symm
    _ = μ.toMeasure.map project := by rw [hr ν μ h e]

theorem limitCascade_of_transfers (hc : UnitClosedStatement) (hm : BlockMapsStatement)
    (hp : ProjectionStatement) (hg : MatrixGramStatement) (hd : LimitGeometryStatement)
    (he : ProjectInvariantStatement) (hv : LimitEventsStatement) (ht : EventsToGGStatement)
    (hr : LimitPairStatement) : LimitCascadeStatement := by
  intro ν μ h
  have ha : ∀ᵐ R ∂(μ.map project).toMeasure, R ∈ unitArrays :=
    (ae_map_iff hp.measurable.aemeasurable hc.measurableSet).mpr (hd hg ν μ h)
  exact ⟨⟨ha.mono (fun _ hz => hz.1), he ν μ h⟩, ha.mono (fun _ hz => hz.2),
    ht _ (hv hm hp ν μ h), hr hm hp ν μ h⟩

theorem approximation_of_limit (hx : LimitExistsStatement) (hl : LimitCascadeStatement)
    (hu : SingleValuedStatement) : ApproximationStatement := by
  intro hg ν
  refine ⟨hx ν, ?_⟩
  intro μ h P
  exact ⟨fun hP => hu hg ν P _ hP (hl ν μ h), fun hP => hP.symm ▸ hl ν μ h⟩

end Parisi.CascadeClassification
