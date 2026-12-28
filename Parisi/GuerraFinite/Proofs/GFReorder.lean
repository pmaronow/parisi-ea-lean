module
public import Parisi.GuerraFinite.Statements.Exchange
import Mathlib.MeasureTheory.Integral.Prod

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private def reorderEquiv (W Ω T : Type) [MeasurableSpace W] [MeasurableSpace Ω]
    [MeasurableSpace T] : W × (Ω × T) ≃ᵐ Ω × (W × T) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun y := (y.2.1, y.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd)
  measurable_invFun := (measurable_snd.fst).prodMk (measurable_fst.prodMk measurable_snd.snd)

private theorem reorderEquiv_measurePreserving (W Ω T : Type) [MeasurableSpace W]
    [MeasurableSpace Ω] [MeasurableSpace T] (Q : Measure W) (μ : Measure Ω) (ρ : Measure T)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    MeasurePreserving (reorderEquiv W Ω T) (Q.prod (μ.prod ρ)) (μ.prod (Q.prod ρ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm)
      (Q.prod (μ.prod ρ)) ((Q.prod μ).prod ρ) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc Q μ ρ)
  have h2 : MeasurePreserving (Prod.map Prod.swap id) ((Q.prod μ).prod ρ) ((μ.prod Q).prod ρ) :=
    (Measure.measurePreserving_swap).prod (MeasurePreserving.id ρ)
  have h3 : MeasurePreserving (MeasurableEquiv.prodAssoc) ((μ.prod Q).prod ρ)
      (μ.prod (Q.prod ρ)) :=
    measurePreserving_prodAssoc μ Q ρ
  exact h3.comp (h2.comp h1)

public theorem GFReorder : Parisi.GFReorderStatement := by
  intro W Ω T _ _ _ Q μ ρ _ _ _ F hF
  have hmp := reorderEquiv_measurePreserving W Ω T Q μ ρ
  have hG : Integrable (fun x : Ω × (W × T) => F (x.2.1, x.1, x.2.2)) (μ.prod (Q.prod ρ)) :=
    (hmp.integrable_comp_emb (reorderEquiv W Ω T).measurableEmbedding).mp hF
  calc (∫ t, F t ∂(Q.prod (μ.prod ρ)))
      = ∫ x, (fun y : Ω × (W × T) => F (y.2.1, y.1, y.2.2)) (reorderEquiv W Ω T x)
          ∂(Q.prod (μ.prod ρ)) := rfl
    _ = ∫ y, F (y.2.1, y.1, y.2.2) ∂(μ.prod (Q.prod ρ)) :=
        hmp.integral_comp' (fun y : Ω × (W × T) => F (y.2.1, y.1, y.2.2))
    _ = ∫ a, ∫ wz, F (wz.1, a, wz.2) ∂(Q.prod ρ) ∂μ :=
        MeasureTheory.integral_prod (fun y : Ω × (W × T) => F (y.2.1, y.1, y.2.2)) hG

end Parisi.GuerraFinite.Proofs
