module
public import Parisi.GrowingComparison.Statements.Close

namespace Parisi.GrowingComparison.Proofs

public theorem gcCross : Parisi.gcCrossStatement := by
  unfold Parisi.gcCrossStatement
  intro p d L B A m T K E hB hs hx hP hK he hE i hg
  have h := (hP m 2 2 2 B hB hx i).2 hs
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK he) hg
  unfold Parisi.gcZ
  linarith

end Parisi.GrowingComparison.Proofs
