module
public import Parisi.AtCurvature.Statements.Pair
public import Parisi.ParisiMinimum.Proofs.SelectedPair

namespace Parisi.AtCurvature.Proofs

public theorem PublicPair : Parisi.AtCurvature.PublicPairStatement := by
  intro hRec hMin p
  exact Parisi.ParisiMinimum.Proofs.SelectedPair hRec hMin p

end Parisi.AtCurvature.Proofs
