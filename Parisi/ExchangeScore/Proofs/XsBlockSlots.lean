module
public import Parisi.ExchangeScore.Statements.Trace

namespace Parisi.ExchangeScore.Proofs

private theorem xsPairs_congr_of_agree (n : ℕ) (P Q : ℕ → ℕ → ℝ)
    (h : ∀ a b, a < n + 2 → b < n + 2 → P a b = Q a b) :
    Parisi.xsPairs n P = Parisi.xsPairs n Q := by
  have h1 : (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, P a b) =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, Q a b := by
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha hb
    exact h a b (by omega) (by omega)
  have h2 : (∑ a ∈ Finset.range n, P a n) = ∑ a ∈ Finset.range n, Q a n := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    exact h a n (by omega) (by omega)
  have h3 : P n (n + 1) = Q n (n + 1) := h n (n + 1) (by omega) (by omega)
  unfold Parisi.xsPairs
  rw [h1, h2, h3]

private theorem xsBlock_first {d : Parisi.Dim} {L : Parisi.Side} (n : ℕ) (j : Parisi.XsJ d L)
    (U : Parisi.Spatial.Test d L) (hU : Parisi.Spatial.First n U) :
    Parisi.Spatial.First (n + 2) (Parisi.xsBlock n j U) := by
  intro σ τ h
  have hagree : ∀ i < n, σ i = τ i := fun i hi => h i (by omega)
  have hUe : U σ = U τ := hU σ τ hagree
  have hP : Parisi.xsPairs n (fun a b => Parisi.feature (σ a) j * Parisi.feature (σ b) j) =
      Parisi.xsPairs n (fun a b => Parisi.feature (τ a) j * Parisi.feature (τ b) j) := by
    apply xsPairs_congr_of_agree
    intro a b ha hb
    rw [h a ha, h b hb]
  dsimp only [Parisi.xsBlock]
  rw [hUe, hP]

public theorem XsBlockSlots : Parisi.XsBlockSlotsStatement := by
  intro d L n j U hU
  exact xsBlock_first n j U hU

end Parisi.ExchangeScore.Proofs
