module
public import Parisi.ExchangeScore.Statements.Finite

namespace Parisi.ExchangeScore.Proofs

open Parisi

private theorem xsSum_congr_of_lt {d : Dim} {L : Side} (n : ℕ) (j : XsJ d L)
    (σ τ : Parisi.Spatial.Config d L) (h : ∀ i < n + 1, σ i = τ i) :
    xsSum n j σ = xsSum n j τ := by
  unfold xsSum
  exact Finset.sum_congr rfl (fun a ha =>
    by rw [h a (Nat.lt_succ_of_lt (Finset.mem_range.mp ha))])

public theorem XsInsertSlots : Parisi.XsInsertSlotsStatement := by
  intro d L n j U hU σ τ hστ
  have hlt : ∀ i < n, σ i = τ i := fun i hi => hστ i (Nat.lt_succ_of_lt hi)
  have hUστ : U σ = U τ := hU σ τ hlt
  have hsum : xsSum n j σ = xsSum n j τ := xsSum_congr_of_lt n j σ τ hστ
  have hn : feature (σ n) j = feature (τ n) j := by
    rw [hστ n (Nat.lt_succ_self n)]
  dsimp only [xsInsert]
  rw [hUστ, hsum, hn]

end Parisi.ExchangeScore.Proofs
