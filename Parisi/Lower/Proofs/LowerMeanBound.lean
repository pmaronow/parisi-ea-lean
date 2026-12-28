module
public import Parisi.Lower.Statements.Field

namespace Parisi.Lower.Proofs

private lemma mean_norm_le_aux {V : Type} [Fintype V] [Nonempty V] (x : V → ℝ) (B : ℝ)
    (h : ∀ i, ‖x i‖ ≤ B) : ‖Parisi.mean x‖ ≤ B := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hcardNorm : ‖(Fintype.card V : ℝ)‖ = (Fintype.card V : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hcard.le]
  unfold Parisi.mean
  rw [norm_div, hcardNorm, div_le_iff₀ hcard]
  calc ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : V, B := Finset.sum_le_sum fun i _ => h i
    _ = (Fintype.card V : ℝ) * B := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = B * (Fintype.card V : ℝ) := mul_comm _ _

public theorem LowerMeanBound : Parisi.LowerMeanBoundStatement := by
  intro V _ _ x B h
  exact mean_norm_le_aux x B h

end Parisi.Lower.Proofs
