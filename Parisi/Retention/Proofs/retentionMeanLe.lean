module
public import Parisi.Retention.Statements.Finite

namespace Parisi.Retention.Proofs

public theorem retentionMeanLe : Parisi.retentionMeanLeStatement := by
  intro V _ _ f c hf
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold Parisi.mean
  rw [div_le_iff₀ hpos]
  have hsum : ∑ x : V, f x ≤ ∑ _x : V, c :=
    Finset.sum_le_sum (fun i _ => hf i)
  have hconst : ∑ _x : V, c = c * (Fintype.card V : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [hconst] at hsum
  exact hsum

end Parisi.Retention.Proofs
