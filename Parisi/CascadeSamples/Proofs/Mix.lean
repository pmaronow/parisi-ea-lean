module
public import Parisi.CascadeSamples.Statements.Sampling

namespace Parisi.CascadeSamples.Proofs

open MeasureTheory ProbabilityTheory Parisi.Cascade OAI.IsingPerceptron

private lemma measurable_decode_aux (r : ℕ) : Measurable (decode r) := by
  refine Measurable.of_eval (fun i => ?_)
  exact (measurable_of_countable (label r).symm).comp (measurable_pi_apply i)

private lemma bind_map_aux {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) {f : α → β} (hf : Measurable f)
    {κ : β → Measure γ} (hκ : Measurable κ) :
    (μ.map f).bind κ = μ.bind (fun a => κ (f a)) := by
  unfold Measure.bind
  rw [Measure.map_map hκ hf]
  rfl

public theorem Mix : Parisi.CascadeSamples.MixStatement := by
  intro r b m hT hw hr ha
  have hdec : Measurable (decode r) := measurable_decode_aux r
  have hR : Measurable (fun w : Law (Branches r) => (replicas w).toMeasure) :=
    measurable_subtype_coe.comp hr
  have hKd : Measurable (⇑(Kernel.map
      (probabilityReplicaKernel (labeledLeafLaw r) (measurable_labeledLeafLaw r)) (decode r))) :=
    (Kernel.map _ (decode r)).measurable
  refine ⟨hdec, ?_⟩
  rw [cascadeReplicaLaw, MeasureTheory.Measure.map_comp _ _ hdec]
  rw [← hT.map_eq, bind_map_aux _ hT.measurable hKd]
  rw [show (weightLaw m).toMeasure = (forestLaw m).toMeasure.map (weights m) from rfl,
    bind_map_aux _ hw hR]
  apply Measure.bind_congr_right
  filter_upwards [ha] with ω hω
  rw [Kernel.map_apply _ hdec]
  exact hω.map_eq

end Parisi.CascadeSamples.Proofs
