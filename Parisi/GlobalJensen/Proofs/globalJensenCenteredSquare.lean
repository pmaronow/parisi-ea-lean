module
public import Parisi.GlobalJensen.Statements.Pointwise
import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.GlobalJensen.Proofs

open Parisi

private theorem mean_sub_const_eq {V : Type} [Fintype V] (r : V → ℝ) (q : ℝ)
    (hc : (Fintype.card V : ℝ) ≠ 0) :
    Parisi.mean r - q = Parisi.mean (fun x => r x - q) := by
  unfold Parisi.mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ q hc]

public theorem globalJensenCenteredSquare : Parisi.globalJensenCenteredSquareStatement := by
  unfold Parisi.globalJensenCenteredSquareStatement
  intro V hF hN r q
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmean : Parisi.mean r - q = Parisi.mean (fun x => r x - q) :=
    mean_sub_const_eq r q hc
  have h := sum_div_card_sq_le_sum_sq_div_card (s := (Finset.univ : Finset V))
    (f := fun x => r x - q)
  rw [Finset.card_univ] at h
  rw [hmean]
  unfold Parisi.mean
  exact h

end Parisi.GlobalJensen.Proofs
