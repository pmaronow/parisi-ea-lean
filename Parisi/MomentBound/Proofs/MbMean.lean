module
public import Parisi.MomentBound.Statements.Tests

namespace Parisi.MomentBound.Proofs

private theorem mean_le_of_le_const {V : Type} [Fintype V] [Nonempty V]
    (a : V → ℝ) (B : ℝ) (h : ∀ x, a x ≤ B) : Parisi.mean a ≤ B := by
  unfold Parisi.mean
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  have hsum : ∑ x, a x ≤ ∑ _x : V, B := Finset.sum_le_sum fun x _ => h x
  have hconst : ∑ _x : V, B = (Fintype.card V : ℝ) * B := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [hconst, mul_comm] at hsum
  exact hsum

public theorem MbMean : Parisi.MbMeanStatement := by
  intro d L a B h
  exact mean_le_of_le_const a B h

end Parisi.MomentBound.Proofs
