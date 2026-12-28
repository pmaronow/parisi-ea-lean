module
public import Parisi.ComparisonRecursion.Statements.Telescope

namespace Parisi.ComparisonRecursion.Proofs

open Parisi MeasureTheory

private theorem crAeReplicasMem {X : Type} [MeasurableSpace X] (ν : Law X) (E : Set X)
    (h : ∀ᵐ x ∂ν.toMeasure, x ∈ E) :
    ∀ᵐ σ ∂(replicas ν).toMeasure, ∀ j, σ j ∈ E := by
  unfold replicas
  rw [Measure.coe_toProbabilityMeasure, ae_all_iff]
  intro j
  refine ae_of_ae_map (f := fun σ : ℕ → X => σ j) (p := fun y => y ∈ E)
    (measurable_pi_apply j).aemeasurable ?_
  rw [Measure.infinitePi_map_eval]
  exact h

private theorem crMeasurablePinEvent {V : Type} (B : Finset V) :
    MeasurableSet (pinEvent B) := by
  have hset : pinEvent B = ⋂ x ∈ B, (fun σ : Spin V => σ x) ⁻¹' {true} := by
    ext σ
    simp [pinEvent]
  rw [hset]
  exact Finset.measurableSet_biInter B fun x _ =>
    measurable_pi_apply x (measurableSet_singleton true)

private theorem crPinnedToMeasure {V : Type} (G : Law (Spin V)) (B : Finset V)
    (h : G.toMeasure (pinEvent B) ≠ 0) :
    (pinned G B).toMeasure = ProbabilityTheory.cond G.toMeasure (pinEvent B) := by
  have hP : pinned G B =
      ⟨ProbabilityTheory.cond G.toMeasure (pinEvent B),
        ProbabilityTheory.cond_isProbabilityMeasure h⟩ := by
    unfold pinned
    simp [h]
    rfl
  rw [hP]
  rfl

public theorem CRPinSupport : Parisi.CRPinSupportStatement := by
  intro d L B G hpos
  have hne : G.toMeasure (pinEvent B) ≠ 0 := by
    intro h0
    simp only [measureReal_def, h0, ENNReal.toReal_zero, lt_self_iff_false] at hpos
  apply crAeReplicasMem
  rw [crPinnedToMeasure G B hne]
  exact ProbabilityTheory.ae_cond_mem (crMeasurablePinEvent B)

end Parisi.ComparisonRecursion.Proofs
