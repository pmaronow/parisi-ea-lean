module
public import Parisi.TorusProfile.Statements.Rows

namespace Parisi.TorusProfile.Proofs

private theorem card_cast_eq (d : Dim) (L : Side) (x : Torus d L)
    (h : (neighbors x).val.card = 2 * d.val) :
    ((neighbors x).val.card : ℝ) = 2 * (d.val : ℝ) := by
  rw [h]
  norm_num

private theorem two_mul_dim_ne_zero (d : Dim) : (2 * (d.val : ℝ)) ≠ 0 := by
  have hd : (0 : ℝ) < (d.val : ℝ) := Nat.cast_pos.mpr d.pos
  exact (mul_pos (by norm_num) hd).ne'

public theorem tpRowMass : Parisi.tpRowMassStatement := by
  intro d L x hcard hrow
  have h1 := hrow (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h1
  rw [card_cast_eq d L x hcard, div_self (two_mul_dim_ne_zero d)] at h1
  exact h1

end Parisi.TorusProfile.Proofs
