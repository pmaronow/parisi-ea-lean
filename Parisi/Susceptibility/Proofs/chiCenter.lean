module
public import Parisi.Susceptibility.Statements.Estimates

namespace Parisi.Susceptibility.Proofs

open Finset

private theorem chiCenter_sum_sub (V : Type) [Fintype V] (f : V → ℝ) (N w : ℝ)
    (hN : (Fintype.card V : ℝ) = N) :
    ∑ z, (f z - w) = (∑ z, f z) - N * w := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]

public theorem chiCenter : Parisi.chiCenterStatement := by
  unfold Parisi.chiCenterStatement
  intro V _ f N w hN hpos
  have key : (∑ z, f z) / N - w = ((∑ z, f z) - N * w) / N := by
    rw [sub_div, mul_div_cancel_left₀ w hpos.ne']
  rw [key, chiCenter_sum_sub V f N w hN, abs_div, abs_of_pos hpos]

end Parisi.Susceptibility.Proofs
