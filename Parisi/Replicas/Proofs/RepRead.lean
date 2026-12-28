module
public import Parisi.Replicas.Statements.Mixture

namespace Parisi.Replicas.Proofs

open MeasureTheory

private lemma repDraw_toMeasure_eq {V : Type} [Countable V] {k : ℕ} (A : Fin k → Window V)
    (G : Law (Spin V)) :
    (repDraw A G).toMeasure = (replicas G).toMeasure.map (repTuple A) :=
  rfl

private lemma repTuple_measurePreserving {V : Type} [Countable V] {k : ℕ} (A : Fin k → Window V)
    (G : Law (Spin V)) (hA : Measurable (repTuple A)) :
    MeasurePreserving (repTuple A) (replicas G).toMeasure (repDraw A G).toMeasure :=
  ⟨hA, (repDraw_toMeasure_eq A G).symm⟩

private lemma test_integrable {V : Type} [Countable V] {k : ℕ} (A : Fin k → Window V)
    (f : C(Fin k → Arr, ℝ)) (G : Law (Spin V)) :
    Integrable f (repDraw A G).toMeasure :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma test_integral_eq {V : Type} [Countable V] {k : ℕ} (A : Fin k → Window V)
    (f : C(Fin k → Arr, ℝ)) (G : Law (Spin V)) (hA : Measurable (repTuple A)) :
    (∫ R, f R ∂(repDraw A G).toMeasure) = jointEvaluation A f G := by
  rw [repDraw_toMeasure_eq A G,
    integral_map hA.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rfl

public theorem RepRead : Parisi.RepReadStatement := by
  unfold Parisi.RepReadStatement
  intro V hV k A hA f G
  refine ⟨test_integrable A f G, ?_, test_integral_eq A f G hA⟩
  exact (repTuple_measurePreserving A G hA).integrable_comp_of_integrable
    (test_integrable A f G)

end Parisi.Replicas.Proofs
