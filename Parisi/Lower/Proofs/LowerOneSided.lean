module
public import Parisi.Lower.Statements.Expansion

namespace Parisi.Lower.Proofs

open Filter Topology

public theorem LowerOneSided : Parisi.LowerOneSidedStatement := by
  intro A u v x y a B P ha hPB hA hxy hsign ε hε

  have h1 := hA.sub hxy
  rw [sub_zero] at h1

  have hlt : P - ε < B := by linarith
  have h2 : ∀ᶠ n in atTop, P - ε < A n - a * (u n - v n) - a * (x n + y n) :=
    h1.eventually (lt_mem_nhds hlt)
  filter_upwards [h2, hsign] with n h2n hsn

  have hnonneg : 0 ≤ a * (u n + x n + y n - v n) := mul_nonneg ha (by linarith)
  have key : a * (u n + x n + y n - v n) = a * (u n - v n) + a * (x n + y n) := by ring
  linarith

end Parisi.Lower.Proofs
