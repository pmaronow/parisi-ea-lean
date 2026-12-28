module
public import Parisi.ExchangeScore.Statements.Orders

namespace Parisi.ExchangeScore.Proofs

open Parisi Parisi.Spatial

private theorem xsIter_succ_eq {d : Dim} {L : Side} (n j : ℕ) (x s : Torus d L)
    (U : Test d L) :
    xsIter n (j+1) x s U = fun σ => xsIter n j x s U σ * score (n+2*j) x s σ := by
  funext σ
  simp only [xsIter, Finset.prod_range_succ, mul_assoc]

private theorem xsIter_zero_eq {d : Dim} {L : Side} (n : ℕ) (x s : Torus d L)
    (U : Test d L) :
    xsIter n 0 x s U = U := by
  funext σ
  simp [xsIter]

public theorem XsIterSlots : Parisi.XsIterSlotsStatement := by
  unfold XsIterSlotsStatement
  intro d L x s hH n U hU
  unfold xsIterSlots
  intro j
  induction j with
  | zero =>
    rw [xsIter_zero_eq]
    simpa using hU
  | succ j ih =>
    rw [xsIter_succ_eq]
    have h := hH (n+2*j) (xsIter n j x s U) ih
    have e : n + 2*(j+1) = n + 2*j + 2 := by omega
    rw [e]
    exact h

end Parisi.ExchangeScore.Proofs
