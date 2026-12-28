module
public import Parisi.Replicas.Statements.Sampling

namespace Parisi.Replicas.Proofs

open MeasureTheory

private theorem repFactor_core
    (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y × Y → Y) (hT : MeasurePreserving T (μ.prod μ) μ)
    (f g : Y → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ p, f (T p) * g (T p) = f p.1 * g p.2) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have hua : AEStronglyMeasurable (fun x => f x * g x) μ :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hcomp : (fun x => f x * g x) ∘ T = fun p : Y × Y => f p.1 * g p.2 :=
    funext hfg
  have hprod : Integrable (fun p : Y × Y => f p.1 * g p.2) (μ.prod μ) :=
    hf.mul_prod hg
  have hint : Integrable (fun x => f x * g x) μ :=
    (hT.integrable_comp hua).mp (by rw [hcomp]; exact hprod)
  refine ⟨hint, ?_⟩
  have huaMap : AEStronglyMeasurable (fun x => f x * g x) (Measure.map T (μ.prod μ)) := by
    rw [hT.map_eq]
    exact hua
  calc (∫ x, f x * g x ∂μ)
      = ∫ x, f x * g x ∂(Measure.map T (μ.prod μ)) := by rw [hT.map_eq]
    _ = ∫ p, (fun x => f x * g x) (T p) ∂(μ.prod μ) :=
        integral_map hT.measurable.aemeasurable huaMap
    _ = ∫ p : Y × Y, f p.1 * g p.2 ∂(μ.prod μ) :=
        congrArg (fun h : Y × Y → ℝ => ∫ p, h p ∂(μ.prod μ)) hcomp
    _ = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := integral_prod_mul f g

public theorem RepFactor : Parisi.RepFactorStatement := by
  intro Y _ μ _ T hT f g hf hg hfg
  exact repFactor_core Y μ T hT f g hf hg hfg

end Parisi.Replicas.Proofs
