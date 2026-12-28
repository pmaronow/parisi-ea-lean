module
public import Parisi.Bands.Statements.Maps

namespace Parisi.Bands.Proofs

open MeasureTheory

private lemma integrable_of_continuous_compact {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (g : C(Y, ℝ)) :
    Integrable (⇑g) μ :=
  g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (⇑g))

public theorem BandsMapTest : Parisi.BandsMapTestStatement := by
  intro k _hB _hC X _ P F hF f
  have hfm : Measurable (⇑f) := f.continuous.measurable
  have hmap : Integrable (⇑f) (P.map F).toMeasure :=
    integrable_of_continuous_compact (P.map F).toMeasure f
  have hcomp : Integrable (fun x => f (F x)) P.toMeasure := by
    have h : Integrable (⇑f) (P.toMeasure.map F) := hmap
    exact h.comp_measurable hF
  refine ⟨hfm, hmap, hcomp, ?_⟩
  exact integral_map hF.aemeasurable hmap.aestronglyMeasurable

end Parisi.Bands.Proofs
