module
public import Parisi.CascadeSamples.Statements.Array

open MeasureTheory Parisi.Cascade OAI.IsingPerceptron

namespace Parisi.CascadeSamples.Proofs

private theorem cascadeReplicaLaw_reindex_invariant (r : ℕ) (b : ℕ → ℝ) (e : Equiv.Perm ℕ) :
    (cascadeReplicaLaw r b).map (fun σ : ℕ → LabeledLeaf r => fun i => σ (e i)) =
      cascadeReplicaLaw r b := by
  rw [cascadeReplicaLaw_eq_replicaLaw]
  exact replicaLaw_map_reindex _ _ _ e e.injective

private theorem measurable_sample_reindex (r : ℕ) (e : Equiv.Perm ℕ) :
    Measurable (fun σ : ℕ → LabeledLeaf r => fun i => σ (e i)) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (e i)

private theorem measurable_array_reindex (e : Equiv.Perm ℕ) :
    Measurable (fun R : Arr => fun i j => R (e i) (e j)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))

private theorem readArray_reindex {r : ℕ} (q : Fin (r+1) → UnitQ) (e : Equiv.Perm ℕ)
    (σ : Parisi.CascadeSamples.Draws r) :
    Parisi.CascadeSamples.readArray q (fun i => σ (e i)) =
      fun i j => Parisi.CascadeSamples.readArray q σ (e i) (e j) := by
  funext i j
  by_cases h : i = j
  · subst h
    simp [Parisi.CascadeSamples.readArray, Parisi.Cascade.leafArray]
  · have h' : e i ≠ e j := fun h2 => h (e.injective h2)
    simp [Parisi.CascadeSamples.readArray, Parisi.Cascade.leafArray,
      Parisi.CascadeSamples.decode, h, h']

private theorem drawLaw_reindex_measure {r : ℕ} (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ)
    (hq : Measurable (Parisi.CascadeSamples.readArray q)) (e : Equiv.Perm ℕ) :
    ((cascadeReplicaLaw r b).map (Parisi.CascadeSamples.readArray q)).map
          (fun R : Arr => fun i j => R (e i) (e j)) =
      (cascadeReplicaLaw r b).map (Parisi.CascadeSamples.readArray q) := by
  rw [Measure.map_map (measurable_array_reindex e) hq]
  have hfun : (fun R : Arr => fun i j => R (e i) (e j)) ∘
      Parisi.CascadeSamples.readArray q =
      Parisi.CascadeSamples.readArray q ∘ (fun σ : ℕ → LabeledLeaf r => fun i => σ (e i)) := by
    funext σ
    exact (readArray_reindex q e σ).symm
  rw [hfun, ← Measure.map_map hq (measurable_sample_reindex r e),
    cascadeReplicaLaw_reindex_invariant r b e]

public theorem Exchange : Parisi.CascadeSamples.ExchangeStatement := by
  intro r b q hq e
  apply ProbabilityMeasure.toMeasure_injective
  exact drawLaw_reindex_measure b q hq e

end Parisi.CascadeSamples.Proofs
