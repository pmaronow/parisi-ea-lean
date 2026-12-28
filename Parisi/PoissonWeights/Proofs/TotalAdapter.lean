module
public import Parisi.PoissonWeights.Statements.Reindex

namespace Parisi.PoissonWeights.Proofs

public theorem TotalAdapter : Parisi.PoissonWeights.TotalAdapterStatement := by
  intro r m ω h
  calc Parisi.Cascade.totalMass m ω
      = ∑' v, OAI.IsingPerceptron.labeledLeafWeight r (Parisi.PoissonWeights.pack r ω) v :=
        (tsum_congr h).trans ((Parisi.PoissonWeights.encode r).tsum_eq _)
    _ = OAI.IsingPerceptron.rawTreeTotal r (Parisi.PoissonWeights.raw r ω) :=
        (OAI.IsingPerceptron.rawTreeTotal_labeled_eq r _).symm

end Parisi.PoissonWeights.Proofs
