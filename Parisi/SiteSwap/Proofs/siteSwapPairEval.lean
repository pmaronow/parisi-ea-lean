module
public import Parisi.SiteSwap.Statements.Sampling
public import Mathlib.Data.Fin.VecNotation

namespace Parisi.SiteSwap.Proofs

open MeasureTheory

private lemma integral_pair_eq_pi {X : Type} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] (hR : Parisi.Contracts.ReplicasStatement) (G : Parisi.Law X)
    (g : X → X → ℝ) (j : Fin 2 → ℕ) (hj : Function.Injective j) :
    ∫ σ, g (Parisi.sampleAt σ j 0) (Parisi.sampleAt σ j 1) ∂(Parisi.replicas G).toMeasure =
      ∫ v, g (v 0) (v 1) ∂(Measure.pi fun _ : Fin 2 => G.toMeasure) := by
  unfold Parisi.Contracts.ReplicasStatement at hR
  have hmap := (hR.1 X).2 G 2 j hj
  have hmeas : Measurable (fun σ : ℕ → X => Parisi.sampleAt σ j) := by
    unfold Parisi.sampleAt
    exact Measurable.of_eval (fun i => measurable_pi_apply _)
  have hH : Measurable (fun v : Fin 2 → X => g (v 0) (v 1)) := measurable_of_finite _
  rw [← hmap, ProbabilityMeasure.toMeasure_map,
    integral_map hmeas.aemeasurable hH.aestronglyMeasurable]

public theorem siteSwapPairEval : Parisi.siteSwapPairEvalStatement := by
  unfold Parisi.siteSwapPairEvalStatement
  intro hR X _ _ _ G a b hab g
  have hinj01 : Function.Injective (![0, 1] : Fin 2 → ℕ) :=
    Matrix.injective_pair_iff_ne.mpr (by decide)
  have hinjab : Function.Injective (![a, b] : Fin 2 → ℕ) :=
    Matrix.injective_pair_iff_ne.mpr (Nat.ne_of_lt hab)
  calc (∫ σ, g (σ a) (σ b) ∂(Parisi.replicas G).toMeasure)
      = ∫ σ, g (Parisi.sampleAt σ ![a, b] 0) (Parisi.sampleAt σ ![a, b] 1)
          ∂(Parisi.replicas G).toMeasure := rfl
    _ = ∫ v, g (v 0) (v 1) ∂(Measure.pi fun _ : Fin 2 => G.toMeasure) :=
        integral_pair_eq_pi hR G g _ hinjab
    _ = ∫ σ, g (Parisi.sampleAt σ ![0, 1] 0) (Parisi.sampleAt σ ![0, 1] 1)
          ∂(Parisi.replicas G).toMeasure :=
        (integral_pair_eq_pi hR G g _ hinj01).symm
    _ = ∫ σ, g (σ 0) (σ 1) ∂(Parisi.replicas G).toMeasure := rfl

end Parisi.SiteSwap.Proofs
