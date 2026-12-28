module
public import Parisi.LocalChain.Statements.Norm

namespace Parisi.LocalChain.Proofs

public theorem LCNormTransport : Parisi.LCNormTransportStatement := by
  intro d L U M E hU hE hM x y
  show |∑ z, U x z * M z y| ≤ 2 * E
  calc |∑ z, U x z * M z y|
      ≤ ∑ z, |U x z * M z y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, |U x z| * E := by
        apply Finset.sum_le_sum
        intro z _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM z y) (abs_nonneg _)
    _ = (∑ z, |U x z|) * E := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * E := mul_le_mul_of_nonneg_right (hU x) hE

end Parisi.LocalChain.Proofs

public theorem Parisi.LCNormTransport : Parisi.LCNormTransportStatement :=
  Parisi.LocalChain.Proofs.LCNormTransport
