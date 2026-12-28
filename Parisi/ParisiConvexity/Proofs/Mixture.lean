module
public import Parisi.ParisiConvexity.Statements.Potential

namespace Parisi.ParisiConvexity.Proofs

public theorem Mixture : Parisi.ParisiConvexity.MixtureStatement := by
  intro μ ν θ
  apply Subtype.ext
  exact (Paper.parisiMix_measure μ ν θ.val θ.property).symm

end Parisi.ParisiConvexity.Proofs
