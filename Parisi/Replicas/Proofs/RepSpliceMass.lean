module
public import Parisi.Replicas.Statements.Sampling

namespace Parisi.Replicas.Proofs

open MeasureTheory

private lemma replicas_toMeasure_pi {X : Type} [MeasurableSpace X] (G : Law X)
    (S : Finset ℕ) (B : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i)) :
    (replicas G).toMeasure (Set.pi (↑S) B) = ∏ i ∈ S, G.toMeasure (B i) := by
  have h : (replicas G).toMeasure = Measure.infinitePi fun _ : ℕ => G.toMeasure := rfl
  rw [h, Measure.infinitePi_pi (μ := fun _ : ℕ => G.toMeasure) (fun i _ => hB i)]

public theorem RepSpliceMass : Parisi.RepSpliceMassStatement := by
  intro X _ G D S B hB
  rw [Measure.prod_prod,
    replicas_toMeasure_pi G (S.filter fun i => i ∉ D) B hB,
    replicas_toMeasure_pi G (S.filter fun i => i ∈ D) B hB]
  exact Finset.prod_filter_not_mul_prod_filter S (fun i => i ∈ D) (fun i => G.toMeasure (B i))

end Parisi.Replicas.Proofs
