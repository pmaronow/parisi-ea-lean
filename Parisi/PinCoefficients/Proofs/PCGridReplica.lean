module
public import Parisi.PinCoefficients.Statements.Grid

namespace Parisi.PinCoefficients.Proofs

open MeasureTheory ProbabilityTheory
open Parisi

private theorem pinEvent_empty_eq_univ {V : Type} :
    pinEvent (∅ : Finset V) = Set.univ := by
  ext σ
  simp [pinEvent]

private theorem pinned_empty_toMeasure {V : Type} (G : Law (Spin V)) :
    (pinned G ∅).toMeasure = G.toMeasure := by
  have hne : ¬ G.toMeasure (pinEvent (∅ : Finset V)) = 0 := by
    rw [pinEvent_empty_eq_univ, measure_univ]
    exact one_ne_zero
  have key : pinned G ∅ =
      ⟨ProbabilityTheory.cond G.toMeasure (pinEvent (∅ : Finset V)),
        cond_isProbabilityMeasure hne⟩ := dite_eq_right hne
  rw [key]
  change ProbabilityTheory.cond G.toMeasure (pinEvent (∅ : Finset V)) = G.toMeasure
  rw [pinEvent_empty_eq_univ, ProbabilityTheory.cond_univ]

private theorem pinned_empty_eq {V : Type} (G : Law (Spin V)) : pinned G ∅ = G :=
  ProbabilityMeasure.toMeasure_injective (pinned_empty_toMeasure G)

private theorem integral_eval_zero_infinitePi {X : Type} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite X] (G : Law X) (F : X → ℝ) :
    ∫ σ, F (σ 0) ∂(Measure.infinitePi (fun _ : ℕ => G.toMeasure)) =
      ∫ σ, F σ ∂G.toMeasure := by
  have hF : Measurable F := measurable_of_finite F
  have hev : Measurable (fun σ : ℕ → X => σ 0) := measurable_pi_apply 0
  have hmap : (Measure.infinitePi (fun _ : ℕ => G.toMeasure)).map
      (fun σ : ℕ → X => σ 0) = G.toMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ => G.toMeasure) 0
  calc ∫ σ, F (σ 0) ∂(Measure.infinitePi (fun _ : ℕ => G.toMeasure))
      = ∫ x, F x ∂((Measure.infinitePi (fun _ : ℕ => G.toMeasure)).map
          (fun σ : ℕ → X => σ 0)) :=
        (integral_map hev.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x, F x ∂G.toMeasure := by rw [hmap]

public theorem PCGridReplica : Parisi.PCGridReplicaStatement := by
  intro d L G F c
  rw [pinned_empty_eq, integral_const_mul]
  congr 1
  unfold replicas
  exact integral_eval_zero_infinitePi G F

end Parisi.PinCoefficients.Proofs
