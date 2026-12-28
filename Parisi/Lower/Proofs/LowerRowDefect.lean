module
public import Parisi.Lower.Statements.Expansion
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

namespace Parisi.Lower.Proofs

private theorem card_real_pos (V : Type) [Fintype V] [Nonempty V] :
    (0 : ℝ) < (Fintype.card V : ℝ) := by
  exact_mod_cast Fintype.card_pos

private theorem mean_sub_one (V : Type) [Fintype V] [Nonempty V] (r : V → ℝ) :
    Parisi.mean r - 1 = Parisi.mean (fun i => r i - 1) := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt (card_real_pos V)
  unfold Parisi.mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sub_div, div_self hN]

private theorem sq_mean_le (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ) :
    (Parisi.mean f) ^ 2 ≤ Parisi.mean (fun i => f i ^ 2) := by
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) := card_real_pos V
  have key := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := f)
  rw [Finset.card_univ] at key
  unfold Parisi.mean
  rw [div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
  nlinarith [mul_le_mul_of_nonneg_right key hN.le, hN]

public theorem LowerRowDefect : Parisi.LowerRowDefectStatement := by
  intro S
  apply Real.abs_le_sqrt
  unfold Parisi.Local.defect
  rw [mean_sub_one]
  exact sq_mean_le S.V (fun i => Parisi.Local.row S.K i - 1)

end Parisi.Lower.Proofs
