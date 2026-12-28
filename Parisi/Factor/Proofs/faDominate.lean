module
public import Parisi.Factor.Statements.Covariance

namespace Parisi.Factor.Proofs

public theorem faDominate : Parisi.faDominateStatement := by
  intro Ω Y _ _ Q P X f g hX hf hg hle
  have hgX : MeasureTheory.Integrable (g ∘ X) Q.toMeasure :=
    hX.integrable_comp_of_integrable hg
  have hle' : f ≤ fun ω => g (X ω) := fun ω => hle ω
  have hmono : (∫ ω, f ω ∂Q.toMeasure) ≤ ∫ ω, g (X ω) ∂Q.toMeasure :=
    MeasureTheory.integral_mono hf hgX hle'
  have hmap : (∫ ω, g (X ω) ∂Q.toMeasure) = ∫ y, g y ∂P.toMeasure := by
    have hm : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.Measure.map X Q.toMeasure) := by
      rw [hX.map_eq]
      exact hg.aestronglyMeasurable
    have := MeasureTheory.integral_map (μ := Q.toMeasure) (f := g)
      hX.measurable.aemeasurable hm
    rw [hX.map_eq] at this
    exact this.symm
  exact hmap ▸ hmono

end Parisi.Factor.Proofs
