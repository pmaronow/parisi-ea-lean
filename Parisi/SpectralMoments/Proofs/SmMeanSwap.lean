module
public import Parisi.SpectralMoments.Statements.Angular

namespace Parisi.SpectralMoments.Proofs

private theorem smMeanSwap_term {I : Type} [Fintype I] (f : I → ℝ) (w : ℝ) :
    Parisi.mean f * w = (∑ i, f i * w) / (Fintype.card I : ℝ) := by
  unfold Parisi.mean
  rw [div_mul_eq_mul_div, Finset.sum_mul]

public theorem SmMeanSwap : Parisi.SmMeanSwapStatement := by
  unfold Parisi.SmMeanSwapStatement
  intro I J _ _ A W f r h
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1 : ∑ k ∈ A, Parisi.mean (fun i => f i k) * W k =
      ∑ k ∈ A, (∑ i, f i k * W k) / (Fintype.card I : ℝ) :=
    Finset.sum_congr rfl (fun k _ => smMeanSwap_term (fun i => f i k) (W k))
  rw [h1, ← Finset.sum_div, Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ r hn]

end Parisi.SpectralMoments.Proofs
