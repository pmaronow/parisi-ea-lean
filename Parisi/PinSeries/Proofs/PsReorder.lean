module
public import Parisi.PinSeries.Statements.Boxes

namespace Parisi.PinSeries.Proofs

open MeasureTheory

public theorem PsReorder : Parisi.PsReorderStatement := by
  intro U V W _ _ _ μ ν κ _ _ _
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := U) (β := V) (γ := W)).symm
      (μ.prod (ν.prod κ)) ((μ.prod ν).prod κ) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc μ ν κ)
  have h2 : MeasurePreserving (Prod.map (Prod.swap : U × V → V × U) (id : W → W))
      ((μ.prod ν).prod κ) ((ν.prod μ).prod κ) :=
    MeasurePreserving.prod Measure.measurePreserving_swap (MeasurePreserving.id κ)
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := V) (β := U) (γ := W))
      ((ν.prod μ).prod κ) (ν.prod (μ.prod κ)) :=
    measurePreserving_prodAssoc ν μ κ
  exact h3.comp (h2.comp h1)

end Parisi.PinSeries.Proofs
