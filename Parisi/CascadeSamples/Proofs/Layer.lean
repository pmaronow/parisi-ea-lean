module
public import Parisi.CascadeSamples.Statements.Forest

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi.Cascade OAI.IsingPerceptron

set_option maxHeartbeats 200000

private lemma arrivals_toMeasure_eq (a : ℝ) :
    (arrivals a).toMeasure = labeledPoissonLaw (intensityComponents (powerIntensity a)) := rfl

private lemma inner_map (r : ℕ) (b : ℕ → ℝ) (T : Flat r → LabeledTree r)
    (hT : MeasurePreserving T (flatLaw r (shiftB b)) (labeledCascadeLaw r (shiftB b)).toMeasure) :
    MeasurePreserving (fun h : ℕ → Flat r => fun l => T (h l))
      (Measure.infinitePi fun _ : ℕ => flatLaw r (shiftB b))
      (Measure.infinitePi fun _ : ℕ => (labeledCascadeLaw r (shiftB b)).toMeasure) := by
  refine ⟨Measurable.of_eval (fun l => hT.measurable.comp (measurable_pi_apply l)), ?_⟩
  rw [Measure.infinitePi_map_pi _ (fun _ => hT.measurable)]
  simp_rw [hT.map_eq]

private lemma outer_map (r : ℕ) (b : ℕ → ℝ) (T : Flat r → LabeledTree r)
    (hT : MeasurePreserving T (flatLaw r (shiftB b)) (labeledCascadeLaw r (shiftB b)).toMeasure) :
    MeasurePreserving (fun g : ℕ → ℕ → Flat r => fun k l => T (g k l))
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => flatLaw r (shiftB b))
      (Measure.infinitePi fun _ : ℕ =>
        Measure.infinitePi fun _ : ℕ => (labeledCascadeLaw r (shiftB b)).toMeasure) := by
  have hi := inner_map r b T hT
  refine ⟨Measurable.of_eval (fun k => hi.measurable.comp (measurable_pi_apply k)), ?_⟩
  rw [Measure.infinitePi_map_pi _ (fun _ => hi.measurable)]
  simp_rw [hi.map_eq]

public theorem Layer : Parisi.CascadeSamples.LayerStatement := by
  intro r b T hT
  have hG := outer_map r b T hT
  have hid : MeasurePreserving (id : Cloud → Cloud) (arrivals (b 0)).toMeasure
      (labeledPoissonLaw (intensityComponents (powerIntensity (b 0)))) :=
    ⟨measurable_id, by rw [Measure.map_id]; exact arrivals_toMeasure_eq (b 0)⟩
  exact hid.prod hG

end Parisi.CascadeSamples.Proofs
