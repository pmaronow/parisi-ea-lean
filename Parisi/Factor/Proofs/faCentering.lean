module
public import Parisi.Factor.Statements.Covariance

namespace Parisi.Factor.Proofs

open MeasureTheory

private lemma faCen_integral_pull {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Y) (X : Ω → Y) (hX : MeasurePreserving X μ ν)
    (g : Y → ℝ) (hg : Integrable g ν) :
    ∫ ω, g (X ω) ∂μ = ∫ y, g y ∂ν := by
  have hae : AEStronglyMeasurable g (Measure.map X μ) := by
    rw [hX.map_eq]
    exact hg.aestronglyMeasurable
  rw [← hX.map_eq]
  exact (integral_map hX.measurable.aemeasurable hae).symm

private lemma faCen_core {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Y) (X : Ω → Y) (hX : MeasurePreserving X μ ν)
    (f : Ω → ℝ) (g : Y → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B)
    (hfi : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun ω => f ω * (g (X ω) - ∫ y, g y ∂ν)) μ ∧
      (∫ ω, (f ω - ∫ η, f η ∂μ) * g (X ω) ∂μ) =
        ∫ ω, f ω * (g (X ω) - ∫ y, g y ∂ν) ∂μ := by
  have hGi : Integrable (fun ω => g (X ω)) μ := hX.integrable_comp_of_integrable hg
  have hGm : ∫ ω, g (X ω) ∂μ = ∫ y, g y ∂ν := faCen_integral_pull μ ν X hX g hg
  have hbound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ B :=
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact hB ω
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hfG : Integrable (fun ω => f ω * g (X ω)) μ := Integrable.bdd_mul hGi hfm hbound
  have hcenter : Integrable (fun ω => g (X ω) - ∫ y, g y ∂ν) μ :=
    hGi.sub (integrable_const _)
  have hfC : Integrable (fun ω => f ω * (g (X ω) - ∫ y, g y ∂ν)) μ :=
    Integrable.bdd_mul hcenter hfm hbound
  refine ⟨hfC, ?_⟩
  have e1 : (fun ω => (f ω - ∫ η, f η ∂μ) * g (X ω)) =
      fun ω => f ω * g (X ω) - (∫ η, f η ∂μ) * g (X ω) :=
    funext fun ω => sub_mul _ _ _
  have e2 : (fun ω => f ω * (g (X ω) - ∫ y, g y ∂ν)) =
      fun ω => f ω * g (X ω) - (∫ y, g y ∂ν) * f ω :=
    funext fun ω => by ring
  have hL : ∫ ω, (f ω - ∫ η, f η ∂μ) * g (X ω) ∂μ =
      (∫ ω, f ω * g (X ω) ∂μ) - (∫ η, f η ∂μ) * ∫ y, g y ∂ν := by
    rw [e1, integral_sub hfG (hGi.const_mul _), integral_const_mul, hGm]
  have hR : ∫ ω, f ω * (g (X ω) - ∫ y, g y ∂ν) ∂μ =
      (∫ ω, f ω * g (X ω) ∂μ) - (∫ y, g y ∂ν) * ∫ η, f η ∂μ := by
    rw [e2, integral_sub hfG (hfi.const_mul _), integral_const_mul]
  rw [hL, hR]
  ring

public theorem faCentering : Parisi.faCenteringStatement := by
  unfold Parisi.faCenteringStatement
  intro Ω Y _ _ Q P X f g hX hfb hfi hg
  obtain ⟨hfm, B, hB⟩ := hfb
  exact faCen_core Q.toMeasure P.toMeasure X hX f g hfm B hB hfi hg

end Parisi.Factor.Proofs
