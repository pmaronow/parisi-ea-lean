module
public import Parisi.Regression.Statements.Bounds
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

namespace Parisi.Regression.Proofs

open Filter Topology Parisi Parisi.Local

private lemma mean_sqrt_rowSq_sq_le {V : Type} [Fintype V] [Nonempty V] (K : Profile V) :
    (mean fun i => Real.sqrt (rowSq K i)) ^ 2 ≤ thin K := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun i => Real.sqrt (rowSq K i))
  have hsq : ∀ i, Real.sqrt (rowSq K i) ^ 2 = rowSq K i := fun i =>
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (K i j))
  simp only [Finset.card_univ, hsq] at hcs
  have hT : thin K = (∑ i, rowSq K i) / Fintype.card V := rfl
  unfold mean
  rw [hT, div_pow, div_le_div_iff₀ (pow_pos hn 2) hn]
  nlinarith [mul_le_mul_of_nonneg_right hcs hn.le]

public theorem RegThin : Parisi.RegThinStatement := by
  unfold Parisi.RegThinStatement
  intro C D hreg
  have hthin : Tendsto (fun k => thin (D k).K) atTop (𝓝 0) := hreg.2.2.2
  have hg : Tendsto (fun k => Real.sqrt (thin (D k).K)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hthin
    rw [Real.sqrt_zero] at h
    exact h
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hg
  · unfold mean
    exact div_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  · exact Real.le_sqrt_of_sq_le (mean_sqrt_rowSq_sq_le (D k).K)

end Parisi.Regression.Proofs
