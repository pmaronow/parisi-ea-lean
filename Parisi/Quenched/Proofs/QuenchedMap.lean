module
public import Parisi.Quenched.Statements.Replica

namespace Parisi

open MeasureTheory

private theorem quenchedMap_core
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y]
    (P : Law X) (T : X → Y) (g : Y → ℝ) (hT : Measurable T) (hg : Continuous g) :
    Integrable g (P.map T).toMeasure ∧
      Integrable (fun x => g (T x)) P.toMeasure ∧
      (∫ y, g y ∂(P.map T).toMeasure) = ∫ x, g (T x) ∂P.toMeasure := by

  have hν : Integrable g (P.map T).toMeasure :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

  have hμ : (P.map T).toMeasure = P.toMeasure.map T :=
    ProbabilityMeasure.toMeasure_map P
  have hgInt : Integrable g (P.toMeasure.map T) := by
    rw [← hμ]
    exact hν

  have hpull : Integrable (fun x => g (T x)) P.toMeasure :=
    hgInt.comp_measurable hT
  refine ⟨hν, hpull, ?_⟩
  rw [hμ]
  exact integral_map hT.aemeasurable hgInt.aestronglyMeasurable

public theorem QuenchedMap : QuenchedMapStatement := by
  intro X Y _ _ _ _ _ P T g hT hg
  exact quenchedMap_core P T g hT hg

end Parisi

namespace Parisi.Quenched.Proofs

public theorem QuenchedMap : Parisi.QuenchedMapStatement := Parisi.QuenchedMap

end Parisi.Quenched.Proofs
