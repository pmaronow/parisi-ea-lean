module
public import Parisi.PinSeries.Statements.Average

namespace Parisi.PinSeries.Proofs

open MeasureTheory

private lemma pull_integral_eq {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F : X → Y} (hF : MeasurePreserving F μ ν)
    (g : Y → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ z, g (F z) ∂μ = ∫ y, g y ∂ν := by
  have h1 : AEStronglyMeasurable g (Measure.map F μ) := by
    rw [hF.map_eq]
    exact hg
  have h2 := integral_map hF.measurable.aemeasurable h1
  rw [hF.map_eq] at h2
  exact h2.symm

public theorem PsPullback : Parisi.PsPullbackStatement := by
  intro X Y _ _ μ ν F hF d L G C B n U h
  dsimp only [Parisi.psBounds, Function.comp_apply] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hF.integrable_comp_of_integrable h1
  · exact hF.integrable_comp_of_integrable h2
  · intro q hq
    obtain ⟨h5, h6⟩ := h3 q hq
    refine ⟨hF.integrable_comp_of_integrable h5, ?_⟩
    have e1 := pull_integral_eq hF _ h5.aestronglyMeasurable
    have e2 := pull_integral_eq hF _ h1.aestronglyMeasurable
    rw [e1, e2]
    exact h6
  · intro he
    have e1 := pull_integral_eq hF _ h1.aestronglyMeasurable
    have e2 := pull_integral_eq hF _ h2.aestronglyMeasurable
    rw [e1, e2]
    exact h4 he

end Parisi.PinSeries.Proofs
