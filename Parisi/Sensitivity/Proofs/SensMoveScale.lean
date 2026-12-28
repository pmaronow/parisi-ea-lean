module
public import Parisi.Sensitivity.Statements.Energy

namespace Parisi.Sensitivity.Proofs

private lemma sqrt_mul_sqrt_le_of_le (b M D : ℝ) (hbM : b ≤ M) :
    Real.sqrt b * Real.sqrt D ≤ Real.sqrt M * Real.sqrt D :=
  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbM) (Real.sqrt_nonneg D)

public theorem SensMoveScale : Parisi.SensMoveScaleStatement := by
  unfold Parisi.SensMoveScaleStatement
  intro x y b M D hbM hx hy
  have h1 : Real.sqrt b * Real.sqrt D ≤ Real.sqrt M * Real.sqrt D :=
    sqrt_mul_sqrt_le_of_le b M D hbM
  calc |x + y| ≤ |x| + |y| := abs_add_le x y
    _ ≤ Real.sqrt b * Real.sqrt D + Real.sqrt b * Real.sqrt D := add_le_add hx hy
    _ ≤ Real.sqrt M * Real.sqrt D + Real.sqrt M * Real.sqrt D := add_le_add h1 h1
    _ = 2 * Real.sqrt M * Real.sqrt D := by ring

end Parisi.Sensitivity.Proofs
