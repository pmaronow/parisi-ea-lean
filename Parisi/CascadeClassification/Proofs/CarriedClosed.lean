module
public import Parisi.CascadeClassification.Statements.Graph
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ArrayGeometry
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace Parisi.CascadeClassification.Proofs

open MeasureTheory Filter Topology Set

public theorem CarriedClosed : Parisi.CascadeClassification.CarriedClosedStatement := by
  unfold Parisi.CascadeClassification.CarriedClosedStatement
  intro D hD
  apply IsSeqClosed.isClosed
  intro L μ hmem hlim
  exact OAI.IsingPerceptron.ae_closed_of_weak_limit hlim hD hmem

end Parisi.CascadeClassification.Proofs
