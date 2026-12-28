module
public import Parisi.NeighborPair.Statements.Averages

namespace Parisi.NeighborPair.Proofs

private lemma npSignSiteMeasurable {d : Dim} {L : Side} (i : ℕ) (x : Torus d L) :
    Measurable (fun σ : Spatial.Config d L => sign (σ i x)) :=
  (measurable_of_countable sign).comp
    ((measurable_pi_apply x).comp (measurable_pi_apply i))

public theorem npPairMeasurable : Parisi.npPairMeasurableStatement := by
  intro d L x z c
  unfold Parisi.npPairTest Parisi.u
  exact ((npSignSiteMeasurable 0 x).mul (npSignSiteMeasurable 1 x)).mul
    ((npSignSiteMeasurable c.labels.1 z).mul (npSignSiteMeasurable c.labels.2 z))

end Parisi.NeighborPair.Proofs
