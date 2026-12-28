module
public import Parisi.ProfileLimit.Statements.Sampling

namespace Parisi.ProfileLimit.Proofs

open MeasureTheory

private theorem plimReplicaMap_aux (X : Type) [MeasurableSpace X] (S : X → X)
    (hS : Measurable S) (G : Parisi.Law X) :
    (Parisi.replicas G).toMeasure.map (fun σ i => S (σ i)) =
      (Parisi.replicas (G.map S)).toMeasure := by
  unfold Parisi.replicas
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => G.toMeasure)
    (f := fun _ : ℕ => S) (fun _ => hS)

public theorem plimReplicaMap : Parisi.plimReplicaMapStatement := by
  intro X _ S hS G
  exact plimReplicaMap_aux X S hS G

end Parisi.ProfileLimit.Proofs
