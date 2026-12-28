module
public import Parisi.Retention.Statements.Growth
public import Mathlib.Algebra.Order.Chebyshev

namespace Parisi.Retention.Proofs

open Parisi Parisi.Local

private lemma row_sq_le_card_mul_rowSq {V : Type} [Fintype V] (K : Profile V) (i : V) :
    row K i ^ 2 ≤ (Fintype.card V : ℝ) * rowSq K i := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun j => K i j)
  simpa [row, rowSq, Finset.card_univ] using h

private lemma sum_row_sq_le_card_mul {V : Type} [Fintype V] (K : Profile V) :
    ∑ i, row K i ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, rowSq K i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => row_sq_le_card_mul_rowSq K i

private lemma mean_row_sq_le_card_mul_thin {V : Type} [Fintype V] [Nonempty V]
    (K : Profile V) :
    (mean (row K)) ^ 2 ≤ (Fintype.card V : ℝ) * thin K := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := hn.ne'
  have hS : (∑ i, row K i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, row K i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := row K)
    simpa [Finset.card_univ] using h
  have hU := mul_le_mul_of_nonneg_left (sum_row_sq_le_card_mul K) hn.le
  have hsum : (∑ i, row K i) ^ 2 ≤ (∑ i, rowSq K i) * (Fintype.card V : ℝ) ^ 2 := by
    calc (∑ i, row K i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i, row K i ^ 2 := hS
      _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) * ∑ i, rowSq K i) := hU
      _ = (∑ i, rowSq K i) * (Fintype.card V : ℝ) ^ 2 := by ring
  have hthin : (Fintype.card V : ℝ) * thin K = ∑ i, rowSq K i := by
    unfold thin mean
    field_simp
  rw [hthin]
  unfold mean
  rw [div_pow, div_le_iff₀ (pow_pos hn 2)]
  exact hsum

public theorem retentionRowThin : Parisi.retentionRowThinStatement := by
  unfold Parisi.retentionRowThinStatement
  intro X
  exact mean_row_sq_le_card_mul_thin X.K

end Parisi.Retention.Proofs
