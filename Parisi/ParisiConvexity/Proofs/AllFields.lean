module
public import Parisi.ParisiConvexity.Statements.Potential
import Parisi.Vendor.Scalar.SKMB.FourPapersCommon.AllFieldMinimizer

namespace Parisi.ParisiConvexity.Proofs

public theorem AllFields : Parisi.ParisiConvexity.AllFieldsStatement := by
  unfold Parisi.ParisiConvexity.AllFieldsStatement
  intro p μ ν hne θ hθ h
  exact FourPapersCommon.parisiPotential_initial_mix_lt_allFields (Real.sqrt p.t) h
    (Real.sqrt_pos.mpr p.ht).ne' μ ν hne θ.val hθ

end Parisi.ParisiConvexity.Proofs
