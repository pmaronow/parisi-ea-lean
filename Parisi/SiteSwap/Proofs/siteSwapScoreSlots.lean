module
public import Parisi.SiteSwap.Statements.Sampling

namespace Parisi.SiteSwap.Proofs

open Parisi.Spatial

private theorem pairScore_eq_of_agree {d : Dim} {L : Side} (x s : Torus d L) (n : ℕ)
    (h : ∀ a b : ℕ, a < n + 2 → b < n + 2 → First (n + 2) (fun σ => pairScore x s σ a b))
    (σ τ : Config d L) (hστ : ∀ i < n + 2, σ i = τ i) (a b : ℕ)
    (ha : a < n + 2) (hb : b < n + 2) :
    pairScore x s σ a b = pairScore x s τ a b :=
  h a b ha hb σ τ hστ

public theorem siteSwapScoreSlots : Parisi.siteSwapScoreSlotsStatement := by
  intro d L x s n h
  unfold First
  intro σ τ hστ
  unfold score
  have h1 : (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, pairScore x s σ a b) =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, pairScore x s τ a b :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha =>
      pairScore_eq_of_agree x s n h σ τ hστ a b
        (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (by have := Finset.mem_range.mp hb; omega)
  have h2 : (∑ a ∈ Finset.range n, pairScore x s σ a n) =
      ∑ a ∈ Finset.range n, pairScore x s τ a n :=
    Finset.sum_congr rfl fun a ha =>
      pairScore_eq_of_agree x s n h σ τ hστ a n
        (by have := Finset.mem_range.mp ha; omega) (by omega)
  have h3 : pairScore x s σ n (n + 1) = pairScore x s τ n (n + 1) :=
    pairScore_eq_of_agree x s n h σ τ hστ n (n + 1) (by omega) (by omega)
  rw [h1, h2, h3]

end Parisi.SiteSwap.Proofs
