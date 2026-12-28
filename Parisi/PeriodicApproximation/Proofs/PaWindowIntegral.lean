module
public import Parisi.PeriodicApproximation.Statements.Projection

namespace Parisi.PeriodicApproximation.Proofs

open MeasureTheory Filter Set
open Parisi Parisi.Contracts

private theorem tuple_continuous {V : Type} {k : ℕ} (A : Fin k → Window V)
    (f : C(Fin k → Arr, ℝ)) (hA : ∀ i, Continuous (window (A i))) :
    Continuous (fun σ : ℕ → Spin V => f (fun i => window (A i) σ)) :=
  f.continuous.comp (continuous_pi fun i => hA i)

private theorem tuple_integrable {V : Type} [Countable V] {k : ℕ} (A : Fin k → Window V)
    (f : C(Fin k → Arr, ℝ)) (hA : ∀ i, Continuous (window (A i))) (G : Law (Spin V)) :
    Integrable (fun σ : ℕ → Spin V => f (fun i => window (A i) σ))
      (replicas G).toMeasure :=
  (tuple_continuous A f hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem tuple_integral_map {V W : Type} [Countable V] {k : ℕ} (A : Fin k → Window V)
    (f : C(Fin k → Arr, ℝ)) (hA : ∀ i, Continuous (window (A i)))
    (φ : (ℕ → Spin W) → (ℕ → Spin V)) (hφ : Measurable φ) (μ : Law (Spin W)) :
    ∫ σ, f (fun i => window (A i) σ) ∂((replicas μ).toMeasure.map φ) =
      ∫ σ, f (fun i => window (A i) (φ σ)) ∂(replicas μ).toMeasure :=
  integral_map hφ.aemeasurable (tuple_continuous A f hA).aestronglyMeasurable

public theorem PaWindowIntegral : Parisi.PaWindowIntegralStatement := by
  unfold Parisi.PaWindowIntegralStatement
  intro hr
  have hcont : ∀ (V : Type) [Countable V] (W : Window V), Continuous (window W) := by
    intro V _ W
    unfold ReplicasStatement at hr
    exact (hr.2.2.2.1 V W).1
  intro d L k A B G hmeas hmap hwin f
  have hA : ∀ i, Continuous (window (A i)) := fun i => hcont _ (A i)
  have hB : ∀ i, Continuous (window (B i)) := fun i => hcont _ (B i)
  refine ⟨tuple_integrable A f hA (G.map (paRepeat L)), tuple_integrable B f hB G, ?_⟩
  unfold jointEvaluation
  rw [hmap, tuple_integral_map A f hA (paRepeatAll (d := d) L) hmeas G]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun σ => congrArg f (funext fun i => hwin i σ)

end Parisi.PeriodicApproximation.Proofs
