module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

private theorem xsProd_finset {n : ℕ} (q : Fin n → ℝ → ℝ) (a : Fin n → ℝ)
    (hq : ∀ i, HasDerivAt (q i) (q i 0 * a i) 0) (s : Finset (Fin n)) :
    HasDerivAt (fun r => ∏ i ∈ s, q i r) ((∏ i ∈ s, q i 0) * ∑ i ∈ s, a i) 0 := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const _ _
  · intro i s hi ih
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ((hq i).mul ih).congr_deriv ?_
    ring

public theorem XsProduct : Parisi.XsProductStatement := by
  unfold Parisi.XsProductStatement Parisi.xsProdRule
  intro n q a hq
  exact xsProd_finset q a hq Finset.univ

end Parisi.ExchangeScore.Proofs
