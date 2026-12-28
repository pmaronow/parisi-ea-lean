module
public import Parisi.GrowingComparison.Statements.Close

namespace Parisi.GrowingComparison.Proofs

public theorem gcSubtract : Parisi.gcSubtractStatement := by
  intro P P' J J' Z Z' Q Q' e u v w hP hP' hPP hJJ hZ hZ'
  have h1 := abs_le.mp hPP
  have h2 := abs_le.mp hJJ
  have h3 := abs_le.mp hZ
  have h4 := abs_le.mp hZ'
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end Parisi.GrowingComparison.Proofs
