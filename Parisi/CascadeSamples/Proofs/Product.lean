module
public import Parisi.CascadeSamples.Statements.Sampling

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory Parisi.Cascade Parisi.Contracts OAI.IsingPerceptron
open scoped ENNReal

private lemma decode_eq_pi (r : ℕ) :
    decode r = fun σ : ℕ → LabeledLeaf r => fun i => (label r).symm (σ i) := rfl

private lemma map_infinitePi_label (r : ℕ) (T : LabeledTree r)
    (he : Measurable (label r).symm) :
    (Measure.infinitePi fun _ : ℕ => labeledLeafLaw r T).map
        (fun σ : ℕ → LabeledLeaf r => fun i => (label r).symm (σ i)) =
      Measure.infinitePi fun _ : ℕ => (labeledLeafLaw r T).map (label r).symm :=
  Measure.infinitePi_map_pi (μ := fun _ : ℕ => labeledLeafLaw r T)
    (f := fun _ : ℕ => (label r).symm) (fun _ => he)

private lemma replicas_toMeasure (r : ℕ) (w : Law (Branches r)) :
    (Measure.infinitePi fun _ : ℕ => w.toMeasure) = (replicas w).toMeasure := by
  unfold replicas
  rfl

public theorem Product : Parisi.CascadeSamples.ProductStatement := by
  unfold Parisi.CascadeSamples.ProductStatement
  intro r T w hw
  have hmeas : Measurable (label r).symm := hw.measurable
  have hmap : (labeledLeafLaw r T).map (label r).symm = w.toMeasure := hw.map_eq
  rw [decode_eq_pi]
  constructor
  · exact Measurable.of_eval (fun i => hmeas.comp (measurable_pi_apply i))
  · rw [map_infinitePi_label r T hmeas, hmap, replicas_toMeasure r w]

end Parisi.CascadeSamples.Proofs
