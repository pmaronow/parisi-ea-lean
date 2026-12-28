module
public import Parisi.CascadeClassification.Statements.Selection
public import Parisi.CascadeClassification.Statements.Approximation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.ProjIcc

public section
open MeasureTheory Set
namespace Parisi.CascadeClassification
open Cascade Contracts

theorem uniqueFiber_of_approximation (he : ExistenceStatement) (ha : ApproximationStatement) :
    UniqueFiberStatement := by
  intro hu hs hd hw ν
  obtain ⟨P, hP⟩ := he hs hd hw ν
  obtain ⟨⟨μ, hμ⟩, h⟩ := ha hu ν
  exact ⟨P, hP, fun Q hQ => ((h μ hμ Q).mp hQ).trans ((h μ hμ P).mp hP).symm⟩

theorem selection_of_unique (hu : UniqueFiberStatement) : SelectionStatement := by
  intro hg hs hd hw ν
  have h := hu hg hs hd hw ν
  have hr : IsCascade ν (rpc ν) := by
    unfold rpc
    exact Classical.epsilon_spec h.exists
  exact ⟨hr, fun _ hP => h.unique hP hr⟩

theorem selectedGraph_of_unique : SelectedGraphStatement := by
  intro hs
  ext ⟨ν, P⟩
  change rpc ν = P ↔ IsCascade ν P
  exact ⟨fun h => h ▸ (hs ν).1, fun h => ((hs ν).2 P h).symm⟩

theorem continuity_of_compact (hg : CompactGraphStatement) (he : SelectedGraphStatement) :
    ContinuityStatement := by
  intro hw hs
  have h : Continuous rpc := continuous_of_isClosed_graph (by rw [he hs]; exact (hg hw).isClosed)
  let := (hw.1 UnitQ).1
  let := (hw.1 Arr).1
  exact ⟨h, h.measurable⟩

theorem marginalMaps_of_weak : MarginalMapsStatement := by
  intro hw
  have hc : Continuous clip01 := continuous_projIcc.comp
    (continuous_subtype_val.comp ((continuous_apply 1).comp (continuous_apply 0)))
  have he : Continuous embed := continuous_subtype_val.subtype_mk _
  have hm : Continuous orderOf := ProbabilityMeasure.continuous_map hc
  let := (hw.1 UnitQ).1
  let := (hw.1 Arr).1
  exact ⟨hc, he, hm, hm.measurable⟩

theorem clip_of_reinclude (hm : MarginalMapsStatement) (hr : ReincludeStatement) :
    ClipStatement := by
  intro hw hd
  obtain ⟨hc, he, hu, hv⟩ := hm hw
  refine ⟨hu, hv, ?_⟩
  intro P hP
  exact ⟨hP.1, hP.2.1, hP.2.2, hr hc he P ((hd.2 P hP).mono fun _ h => h.1 0 1)⟩

theorem representation_of_clip (hc : ClipStatement) : RepresentationStatement := by
  intro hw hd hs P hP
  exact (hs (orderOf P)).2 P ((hc hw hd).2.2 P hP)

theorem sampled_of_unique : SampledStatement := by
  intro hs hu ν r q hq
  obtain ⟨P, hp, h⟩ := hs ν r q hq
  exact hp.symm.trans (congrArg ProbabilityMeasure.toMeasure ((hu ν).2 P h))

end Parisi.CascadeClassification
