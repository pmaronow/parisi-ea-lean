module
public import Parisi.ScheduleBounds.Statements.Schedule

namespace Parisi.ScheduleBounds.Proofs

private theorem starBudget_same (M : ℕ) :
    Parisi.Spatial.starBudget M M = 4*M^2 + 2*M + 2 := by
  unfold Parisi.Spatial.starBudget
  ring

private theorem self_le_sq_of_one_le (M : ℕ) (hM : 1 ≤ M) : M ≤ M^2 := by
  nlinarith

private theorem two_mul_add_two_le (M : ℕ) (hM : 1 ≤ M) : 2*M + 2 ≤ 4*M^2 := by
  have h := self_le_sq_of_one_le M hM
  nlinarith

private theorem one_le_prod (A m : ℕ) (hA : 1 ≤ A) (hm : 1 ≤ m) : 1 ≤ A*m^4 := by
  have h4 : 1 ≤ m^4 := Nat.one_le_pow _ _ hm
  nlinarith

public theorem sbStarPolynomial : Parisi.sbStarPolynomialStatement := by
  intro A m hA hm
  dsimp only
  have hM : 1 ≤ A*m^4 := one_le_prod A m hA hm
  have h8 : 8*A^2*m^8 = 8*(A*m^4)^2 := by ring
  rw [starBudget_same, h8]
  have hkey := two_mul_add_two_le (A*m^4) hM
  constructor
  · nlinarith
  · nlinarith

end Parisi.ScheduleBounds.Proofs
