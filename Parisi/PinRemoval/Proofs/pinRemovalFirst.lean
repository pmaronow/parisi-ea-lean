module
public import Parisi.PinRemoval.Statements.Limit

namespace Parisi.PinRemoval.Proofs

open MeasureTheory

private theorem firstCore {X : Type} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    (G : Parisi.Law X) (n : ℕ) (f : (ℕ → X) → ℝ) (h : (Fin n → X) → ℝ)
    (hfh : ∀ σ : ℕ → X, f σ = h (Parisi.sampleAt σ (fun i : Fin n => i.val)))
    (hmarg : ((Parisi.replicas G).map
        (fun σ : ℕ → X => Parisi.sampleAt σ (fun i : Fin n => i.val))).toMeasure =
      Measure.pi (fun _ : Fin n => G.toMeasure)) :
    Integrable f (Parisi.replicas G).toMeasure ∧
      ∫ σ, f σ ∂(Parisi.replicas G).toMeasure =
        ∫ t, h t ∂Measure.pi (fun _ : Fin n => G.toMeasure) := by
  have hπm : Measurable (fun σ : ℕ → X => Parisi.sampleAt σ (fun i : Fin n => i.val)) := by
    unfold Parisi.sampleAt
    exact Measurable.of_eval fun i => measurable_pi_apply _
  have hhm : Measurable h := measurable_of_finite h
  have hmap : (Parisi.replicas G).toMeasure.map
      (fun σ : ℕ → X => Parisi.sampleAt σ (fun i : Fin n => i.val)) =
      Measure.pi (fun _ : Fin n => G.toMeasure) := by
    rw [← ProbabilityMeasure.toMeasure_map]
    exact hmarg
  have hfeq : f = fun σ : ℕ → X => h (Parisi.sampleAt σ (fun i : Fin n => i.val)) :=
    funext hfh
  have hg : Integrable h ((Parisi.replicas G).toMeasure.map
      (fun σ : ℕ → X => Parisi.sampleAt σ (fun i : Fin n => i.val))) := by
    rw [hmap]
    exact Integrable.of_finite
  have hint : Integrable
      (fun σ : ℕ → X => h (Parisi.sampleAt σ (fun i : Fin n => i.val)))
      (Parisi.replicas G).toMeasure :=
    (integrable_map_measure hhm.aestronglyMeasurable hπm.aemeasurable).mp hg
  refine ⟨?_, ?_⟩
  · rw [hfeq]
    exact hint
  · rw [hfeq, ← hmap, integral_map hπm.aemeasurable hhm.aestronglyMeasurable]

public theorem pinRemovalFirst : Parisi.pinRemovalFirstStatement := by
  intro d L G n f hF hmarg
  refine firstCore G n f (fun t => f (Parisi.Spatial.fill n t)) ?_ hmarg
  intro σ
  show f σ = f (Parisi.Spatial.fill n (Parisi.sampleAt σ (fun i : Fin n => i.val)))
  refine hF σ _ (fun i hi => ?_)
  simp [Parisi.Spatial.fill, Parisi.sampleAt, hi]

end Parisi.PinRemoval.Proofs
