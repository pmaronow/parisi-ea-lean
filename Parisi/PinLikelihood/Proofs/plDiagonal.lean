module
public import Parisi.PinLikelihood.Statements.Scalar

namespace Parisi.PinLikelihood.Proofs

public theorem plDiagonal : Parisi.plDiagonalStatement := by
  intro a r c s hu hr ha h k
  subst hr
  subst ha
  linear_combination (-(h ^ 2) * (c ^ 2 + s ^ 2 + 1)) * hu

end Parisi.PinLikelihood.Proofs
