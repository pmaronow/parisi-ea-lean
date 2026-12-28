module
public import Parisi.TorusProfile.Statements.Translation

namespace Parisi.TorusProfile.Proofs

open MeasureTheory

private lemma tpAtomicMap_measure {X : Type} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : X → X) (hb : Function.Bijective S)
    (hSm : Measurable S) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, μ.real {x} = ν.real {S x}) : μ.map S = ν := by
  refine Measure.ext_of_singleton fun y => ?_
  obtain ⟨x, rfl⟩ := hb.2 y
  rw [Measure.map_apply hSm (measurableSet_singleton _)]
  have hpre : S ⁻¹' {S x} = {x} := by
    ext z
    simp [hb.1.eq_iff]
  rw [hpre]
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp (h x)

public theorem tpAtomicMap : Parisi.tpAtomicMapStatement := by
  intro X _ _ _ S hb hSm P Q h
  apply ProbabilityMeasure.toMeasure_injective
  exact tpAtomicMap_measure S hb hSm P.toMeasure Q.toMeasure h

end Parisi.TorusProfile.Proofs
