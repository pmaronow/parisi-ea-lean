module
public import Parisi.Branch.Statements.Density

namespace Parisi.Branch.Proofs

public theorem BranchUnnormalized : Parisi.BranchUnnormalizedStatement := by
  intro n x hL z τ b
  have hE : x.energy z (Parisi.Branch.extend x.i (τ, b)) =
      x.U (x.parts z).1 τ + Parisi.sign b * (x.H z + x.Y (x.parts z).2.1 τ) :=
    hL z τ b
  dsimp only
  rw [hE]
  cases b
  · simp only [Parisi.sign, Parisi.Branch.Site.plus, Parisi.Branch.Site.s,
      Parisi.Branch.Site.M, Bool.false_eq_true, ite_false, neg_one_mul]
    simp only [← Real.exp_add]
    congr 1
    ring
  · simp only [Parisi.sign, Parisi.Branch.Site.plus, ↓reduceIte, one_mul, mul_one]
    simp only [← Real.exp_add]
    congr 1
    ring

end Parisi.Branch.Proofs
