module
public import Parisi.GuerraFinite.Statements.Exchange

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma gf_push_fubini {E α Ω : Type} [MeasurableSpace E] [MeasurableSpace α]
    [MeasurableSpace Ω] (P : Measure E) [IsFiniteMeasure P] (φ : E → α) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hφ : Measurable φ) (F : α × Ω → ℝ) (hF : Measurable F)
    (hI : Integrable F ((P.map φ).prod μ)) :
    Integrable (fun e => ∫ ω, F (φ e, ω) ∂μ) P ∧
      ∫ e, (∫ ω, F (φ e, ω) ∂μ) ∂P = ∫ t, F t ∂((P.map φ).prod μ) := by
  have hG : StronglyMeasurable (fun w : α => ∫ ω, F (w, ω) ∂μ) :=
    hF.stronglyMeasurable.integral_prod_right'
  have hIG : Integrable (fun w : α => ∫ ω, F (w, ω) ∂μ) (P.map φ) :=
    hI.integral_prod_left
  have hGm : AEStronglyMeasurable (fun w : α => ∫ ω, F (w, ω) ∂μ) (P.map φ) :=
    hG.aestronglyMeasurable
  have hφa : AEMeasurable φ P := hφ.aemeasurable
  refine ⟨?_, ?_⟩
  · exact (integrable_map_measure hGm hφa).mp hIG
  · rw [integral_prod F hI]
    exact (integral_map hφa hGm).symm

public theorem GFForest : Parisi.GFForestStatement := by
  intro V Ω _ _ _ r h m μ _ H hw hJ hI
  have hW : (Parisi.Cascade.weightLaw m).toMeasure =
      (Parisi.Cascade.forestLaw m).toMeasure.map (Parisi.Cascade.weights m) := rfl
  have hpush := gf_push_fubini (Parisi.Cascade.forestLaw m).toMeasure
    (Parisi.Cascade.weights m) μ hw (Parisi.gfJoint h H) hJ (by rw [← hW]; exact hI)
  refine ⟨hpush.1, ?_⟩
  rw [hW]
  exact hpush.2

end Parisi.GuerraFinite.Proofs
