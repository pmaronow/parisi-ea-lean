module
public import Parisi.ScheduleBounds.Statements.Support

namespace Parisi.ScheduleBounds.Proofs

private theorem countAt_upper (A c m j : ℕ) (hA : c + 4 ≤ A) (hm : 1 ≤ m) (hj : j ≤ m) :
    2 + j*c*m^3 ≤ A*m^4 := by
  have h2 : j*c*m^3 ≤ m*c*m^3 := Nat.mul_le_mul (Nat.mul_le_mul hj le_rfl) le_rfl
  have h3 : m*c*m^3 = c*m^4 := by ring
  have h4 : 1 ≤ m^4 := Nat.one_le_pow _ _ hm
  have h5 : (c+4)*m^4 ≤ A*m^4 := Nat.mul_le_mul hA le_rfl
  have h6 : (c+4)*m^4 = c*m^4 + 4*m^4 := by ring
  omega

public theorem sbCount : Parisi.sbCountStatement := by
  unfold Parisi.sbCountStatement
  intro A c m j hA hm hj
  unfold Parisi.Spatial.countAt
  refine ⟨?_, countAt_upper A c m j hA hm hj⟩
  omega

end Parisi.ScheduleBounds.Proofs
