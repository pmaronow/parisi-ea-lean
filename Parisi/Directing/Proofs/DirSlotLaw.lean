module
public import Parisi.Directing.Statements.Fixed

namespace Parisi.Directing.Proofs

open MeasureTheory

private def slotIdx (j : ℕ) : Fin 2 → ℕ := fun i => 2 * j + i.val

private lemma slotIdx_injective (j : ℕ) : Function.Injective (slotIdx j) := by
  intro i k h
  apply Fin.ext
  have h' : 2 * j + i.val = 2 * j + k.val := h
  omega

private lemma pair_measurable {X : Type} [MeasurableSpace X] (j : ℕ) :
    Measurable fun v : ℕ → X => (v (2 * j), v (2 * j + 1)) :=
  (measurable_pi_apply (2 * j)).prodMk (measurable_pi_apply (2 * j + 1))

private lemma test_measurable {X : Type} [MeasurableSpace X]
    (a : X × X → Parisi.Signed) (ha : Measurable a) (g : C(Parisi.Signed, ℝ)) :
    Measurable fun w : Fin 2 → X => g (a (w 0, w 1)) :=
  g.continuous.measurable.comp
    (ha.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))

private lemma dirSlot_measurable {X : Type} [MeasurableSpace X]
    (a : X × X → Parisi.Signed) (ha : Measurable a) (j : ℕ) (g : C(Parisi.Signed, ℝ)) :
    Measurable (Parisi.dirSlot a j g) :=
  g.continuous.measurable.comp (ha.comp (pair_measurable j))

private lemma dirSlot_integrable {X : Type} [MeasurableSpace X]
    (a : X × X → Parisi.Signed) (ha : Measurable a) (G : Parisi.Law X) (j : ℕ)
    (g : C(Parisi.Signed, ℝ)) :
    Integrable (Parisi.dirSlot a j g) (Parisi.replicas G).toMeasure := by
  refine Integrable.of_bound (dirSlot_measurable a ha j g).aestronglyMeasurable ‖g‖ ?_
  exact ae_of_all _ fun v => ContinuousMap.norm_coe_le_norm g _

private lemma replicas_pi_slot (hr : Parisi.Contracts.ReplicasStatement)
    (X : Type) [MeasurableSpace X] (G : Parisi.Law X) (j : ℕ) :
    ((Parisi.replicas G).map (fun σ => Parisi.sampleAt σ (slotIdx j))).toMeasure =
      Measure.pi (fun _ : Fin 2 => G.toMeasure) :=
  (hr.1 X).2 G 2 (slotIdx j) (slotIdx_injective j)

private lemma slot_integral_pi (hr : Parisi.Contracts.ReplicasStatement)
    {X : Type} [MeasurableSpace X] (a : X × X → Parisi.Signed) (ha : Measurable a)
    (G : Parisi.Law X) (j : ℕ) (g : C(Parisi.Signed, ℝ)) :
    ∫ v, Parisi.dirSlot a j g v ∂(Parisi.replicas G).toMeasure =
      ∫ w : Fin 2 → X, g (a (w 0, w 1)) ∂(Measure.pi fun _ : Fin 2 => G.toMeasure) := by
  have hS : Measurable fun v : ℕ → X => Parisi.sampleAt v (slotIdx j) :=
    Measurable.of_eval fun i => measurable_pi_apply (slotIdx j i)
  rw [← replicas_pi_slot hr X G j, ProbabilityMeasure.toMeasure_map,
    integral_map hS.aemeasurable (test_measurable a ha g).aestronglyMeasurable]
  rfl

private lemma dirSlot_integral (hr : Parisi.Contracts.ReplicasStatement)
    {X : Type} [MeasurableSpace X] (a : X × X → Parisi.Signed) (ha : Measurable a)
    (G : Parisi.Law X) (j : ℕ) (g : C(Parisi.Signed, ℝ)) :
    ∫ v, Parisi.dirSlot a j g v ∂(Parisi.replicas G).toMeasure =
      ∫ x, g x ∂(Parisi.dirPairLaw a G).toMeasure := by
  have h0 := slot_integral_pi hr a ha G 0 g
  have h1 := slot_integral_pi hr a ha G j g
  have hψ : AEMeasurable (fun v : ℕ → X => a (v 0, v 1)) (Parisi.replicas G).toMeasure :=
    (ha.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))).aemeasurable
  rw [h1, ← h0]
  unfold Parisi.dirPairLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map hψ g.continuous.aestronglyMeasurable]
  rfl

public theorem DirSlotLaw : Parisi.DirSlotLawStatement := by
  unfold Parisi.DirSlotLawStatement
  intro hr X _ a ha G j g
  exact ⟨dirSlot_integrable a ha G j g, dirSlot_integral hr a ha G j g⟩

end Parisi.Directing.Proofs
