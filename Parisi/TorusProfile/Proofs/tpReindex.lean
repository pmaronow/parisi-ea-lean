module
public import Parisi.TorusProfile.Statements.Disorder

namespace Parisi.TorusProfile.Proofs

open MeasureTheory ProbabilityTheory

private theorem piCongrLeft_apply_comp {I J X : Type} [MeasurableSpace X] (e : J ≃ I)
    (z : I → X) (j : J) :
    (MeasurableEquiv.piCongrLeft (fun _ : J => X) e.symm) z j = z (e j) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : J => X) z (e j)
  simpa using h

private theorem infinitePi_map_reindex {I J X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (e : J ≃ I) :
    (Measure.infinitePi fun _ : I => μ).map
        (MeasurableEquiv.piCongrLeft (fun _ : J => X) e.symm) =
      Measure.infinitePi fun _ : J => μ :=
  Measure.infinitePi_map_piCongrLeft (fun _ : J => μ) e.symm

public theorem tpReindex : Parisi.tpReindexStatement := by
  intro I J X _ μ _ e
  let g : (I → X) ≃ᵐ (J → X) := MeasurableEquiv.piCongrLeft (fun _ : J => X) e.symm
  have hfun : (fun z : I → X => z ∘ e) = ⇑g := by
    funext z j
    exact (piCongrLeft_apply_comp e z j).symm
  have hmap : (Measure.infinitePi fun _ : I => μ).map g =
      Measure.infinitePi fun _ : J => μ :=
    infinitePi_map_reindex μ e
  show MeasurePreserving (fun z : I → X => z ∘ e)
    (Measure.infinitePi fun _ : I => μ) (Measure.infinitePi fun _ : J => μ)
  rw [hfun]
  exact ⟨g.measurable, hmap⟩

end Parisi.TorusProfile.Proofs
