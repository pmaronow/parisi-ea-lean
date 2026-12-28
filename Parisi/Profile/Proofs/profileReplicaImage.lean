module
public import Parisi.Profile.Statements.Kernels

namespace Parisi.Profile.Proofs

open MeasureTheory ProbabilityTheory

private lemma coordBlock_measurable (T : Type) [MeasurableSpace T] (n : ℕ) :
    Measurable (fun σ : ℕ → T => fun (b : Fin n) => σ b.val) :=
  measurable_pi_iff.mpr (fun b => measurable_pi_apply b.val)

private lemma mapBlock_measurable (T : Type) [MeasurableSpace T] (n : ℕ) (f : T → ℝ)
    (hf : Measurable f) :
    Measurable (fun x : Fin n → T => fun (b : Fin n) => f (x b)) :=
  measurable_pi_iff.mpr (fun b => hf.comp (measurable_pi_apply b))

private lemma pi_image (T : Type) [MeasurableSpace T] (G : Law T) (n : ℕ) (f : T → ℝ)
    (hf : Measurable f) :
    (Measure.pi fun _ : Fin n => (G.map f).toMeasure) =
      (Measure.pi fun _ : Fin n => G.toMeasure).map
        (fun x : Fin n → T => fun (b : Fin n) => f (x b)) :=
  (Measure.pi_map_pi (ι := Fin n) (μ := fun _ : Fin n => G.toMeasure)
    (f := fun _ : Fin n => f) (fun _ => hf.aemeasurable)).symm

public theorem profileReplicaImage : Parisi.profileReplicaImageStatement := by
  intro T inst G n f hf hlead
  calc (Measure.pi fun _ : Fin n => (G.map f).toMeasure)
      = (Measure.pi fun _ : Fin n => G.toMeasure).map
          (fun x : Fin n → T => fun (b : Fin n) => f (x b)) := pi_image T G n f hf
    _ = ((replicas G).toMeasure.map (fun σ (b : Fin n) => σ b.val)).map
          (fun x : Fin n → T => fun (b : Fin n) => f (x b)) := by rw [hlead]
    _ = (replicas G).toMeasure.map
          ((fun x : Fin n → T => fun (b : Fin n) => f (x b)) ∘
            (fun σ (b : Fin n) => σ b.val)) :=
        Measure.map_map (mapBlock_measurable T n f hf) (coordBlock_measurable T n)
    _ = (replicas G).toMeasure.map (fun σ (b : Fin n) => f (σ b.val)) := rfl

end Parisi.Profile.Proofs
