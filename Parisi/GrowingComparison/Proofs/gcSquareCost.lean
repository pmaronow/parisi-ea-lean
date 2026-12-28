module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

public theorem gcSquareCost : Parisi.gcSquareCostStatement := by
  unfold Parisi.gcSquareCostStatement
  intro x y u v P K r e hy hP hPK hr hre hcost hx hu hv
  have hK : 0 ≤ K := le_trans hP hPK
  have hb : 0 ≤ 2*y+8*r := by linarith

  have h1 : P * v ≤ P * (2*y+8*r) := mul_le_mul_of_nonneg_left hv hP
  have h2 : P * (2*y+8*r) ≤ K * (2*y+8*r) := mul_le_mul_of_nonneg_right hPK hb
  have hu' : u ≤ K * (2*y+8*r) := le_trans hu (le_trans h1 h2)

  have hc : 0 ≤ 16*K+8 := by linarith
  have h3 : (16*K+8) * r ≤ (16*K+8) * e^2 := mul_le_mul_of_nonneg_left hre hc
  have h4 : (16*K+8) * r ≤ e := le_trans h3 hcost

  have h5 : x ≤ 2 * (K * (2*y+8*r)) + 8 * r := by linarith
  have h6 : 2 * (K * (2*y+8*r)) + 8 * r = 4*K*y + (16*K+8) * r := by ring
  linarith

end Parisi.GrowingComparison.Proofs
