module
public import Parisi.Typical.Statements.Geometry
public import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.Typical.Proofs

open Parisi.Local

private lemma rowMean_nonneg {V : Type} [Fintype V] (K : Profile V) :
    0 ≤ mean (fun i => |row K i - 1|) := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Nat.cast_nonneg _)

private lemma rowMean_le_sqrt_defect {V : Type} [Fintype V] (K : Profile V) :
    mean (fun i => |row K i - 1|) ≤ Real.sqrt (defect K) := by
  apply Real.le_sqrt_of_sq_le
  have key := sum_div_card_sq_le_sum_sq_div_card
    (s := (Finset.univ : Finset V)) (f := fun i => |row K i - 1|)
  rw [Finset.card_univ] at key
  have h2 : (∑ i : V, |row K i - 1| ^ 2) = ∑ i : V, (row K i - 1) ^ 2 := by
    simp only [sq_abs]
  rw [h2] at key
  unfold defect mean
  exact key

public theorem TypicalRowBound : Parisi.TypicalRowBoundStatement := by
  unfold Parisi.TypicalRowBoundStatement
  intro D
  exact ⟨rowMean_nonneg D.K, rowMean_le_sqrt_defect D.K⟩

end Parisi.Typical.Proofs
