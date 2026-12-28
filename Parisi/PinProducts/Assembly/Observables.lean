module
public import Parisi.PinProducts.Statements.Observables

public section
open MeasureTheory
namespace Parisi
open Spatial

theorem PPReplica_of_projection (rep : Contracts.ReplicasStatement)
    (char : PPCharStatement) (avg : PPAverageStatement)
    (ev : PPReplicaEvalStatement) : PPReplicaStatement := by
  intro p i d L B k T last
  apply integral_congr_ae
  filter_upwards with e
  let g := PP.G p i B e
  exact (ev d L k T last g
    ((rep.1 (Spin (Torus d L))).2 g (k+1) Fin.val Fin.val_injective)
    (fun A => ((avg d L A (fun σ => (char d L A σ).1)).2 g).2)).2

theorem PPObservables_of_steps (rep : Contracts.ReplicasStatement)
    (char : PPCharStatement) (avg : PPAverageStatement) (atom : PPAtomBoundsStatement)
    (obs : PPCharTestStatement) (ev : PPReplicaEvalStatement) : PPObservablesStatement := by
  refine ⟨PPReplica_of_projection rep char avg ev, ?_, ?_⟩
  · intro d L last
    have h := avg d L last (fun σ => (char d L last σ).1)
    exact atom d L last h.1 (fun g => (h.2 g).1)
  · intro d L k T last
    exact obs d L k T last (fun A σ => (char d L A σ).1)

end Parisi
