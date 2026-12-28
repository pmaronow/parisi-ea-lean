module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

private lemma abs_sign_eq_one (b : Bool) : |Parisi.sign b| = 1 := by
  cases b <;> simp [Parisi.sign]

private lemma abs_u_le_one {V : Type} (σ : ℕ → Parisi.Spin V) (z : V) :
    |Parisi.u σ 0 1 z| ≤ 1 := by
  rw [Parisi.u, abs_mul, abs_sign_eq_one, abs_sign_eq_one, one_mul]

public theorem MbXBound : Parisi.MbXBoundStatement := by
  unfold Parisi.MbXBoundStatement Parisi.mbRep Parisi.mbCoeffBounds
  intro d L hrep hbound σ x
  rw [hrep σ x]
  calc |∑ z, Parisi.mbCoeff x z * Parisi.u σ 0 1 z|
      ≤ ∑ z, |Parisi.mbCoeff x z * Parisi.u σ 0 1 z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |Parisi.mbCoeff x z| * |Parisi.u σ 0 1 z| := by
        simp only [abs_mul]
    _ ≤ ∑ z, |Parisi.mbCoeff x z| := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_u_le_one σ z)
    _ ≤ 2 := (hbound x).1

end Parisi.MomentBound.Proofs
