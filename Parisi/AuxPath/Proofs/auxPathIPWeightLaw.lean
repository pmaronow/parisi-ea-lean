module
public import Parisi.AuxPath.Statements.IPIndex

namespace Parisi.AuxPath.Proofs

open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
open scoped ENNReal
open Parisi.AuxPath.IP

private theorem push_congr_of_ae {Ω Λ Δ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSpace Δ] (P : Measure Ω) (lab : Ω → Λ) (D : Λ → Δ) (W : Ω → Δ)
    (hlab : Measurable lab) (hD : Measurable D) (h : (D ∘ lab) =ᵐ[P] W) :
    (P.map lab).map D = P.map W := by
  rw [Measure.map_map hD hlab, Measure.map_congr h]

public theorem auxPathIPWeightLaw : Parisi.auxPathIPWeightLawStatement := by
  intro hForest hSplit hNodes hNorm hLabels hWM n b hb

  have hlab : MeasurePreserving (labelForest n)
      (Parisi.Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure
      (labeledCascadeLaw n b).toMeasure :=
    hForest hSplit hNodes n b

  have hD : Measurable (decodedWeights n) := (hWM n (fun i : Fin n => b i.val)).2

  have hF : MeasurePreserving (labeledTreeForget n)
      (labeledCascadeLaw n b).toMeasure (rawCascadeLaw n b).toMeasure :=
    ⟨measurable_labeledTreeForget n, labeledCascadeLaw_forget n b⟩
  have hG : MeasurePreserving (labeledTreeForget n ∘ labelForest n)
      (Parisi.Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure
      (rawCascadeLaw n b).toMeasure :=
    hF.comp hlab

  have hae : ∀ᵐ T ∂(rawCascadeLaw n b).toMeasure,
      0 < rawTreeTotal n T ∧ rawTreeTotal n T < ∞ :=
    (rawCascade_total_moments n b hb).1
  have hw : ∀ᵐ w ∂(Parisi.Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure,
      0 < rawTreeTotal n (labeledTreeForget n (labelForest n w)) ∧
        rawTreeTotal n (labeledTreeForget n (labelForest n w)) < ∞ :=
    hG.quasiMeasurePreserving.ae hae

  have heq : (decodedWeights n ∘ labelForest n) =ᵐ[
      (Parisi.Cascade.forestLaw (fun i : Fin n => b i.val)).toMeasure]
      Parisi.Cascade.weights (fun i : Fin n => b i.val) := by
    filter_upwards [hw] with w hw'
    exact hNorm hLabels n (fun i : Fin n => b i.val) w hw'.1 hw'.2

  have hmap : (labeledCascadeLaw n b).toMeasure.map (decodedWeights n) =
      (Parisi.Cascade.weightLaw (fun i : Fin n => b i.val)).toMeasure := by
    rw [← hlab.map_eq]
    exact push_congr_of_ae _ (labelForest n) (decodedWeights n)
      (Parisi.Cascade.weights (fun i : Fin n => b i.val))
      hlab.measurable hD heq
  exact ⟨hD, hmap⟩

end Parisi.AuxPath.Proofs
