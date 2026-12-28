module
public import Parisi.ExchangeScore.Statements.Rows

namespace Parisi.ExchangeScore.Proofs

open Parisi.Spatial

private theorem u_eq_of_agree {V : Type} (σ τ : ℕ → Parisi.Spin V) (a b : ℕ)
    (ha : σ a = τ a) (hb : σ b = τ b) : Parisi.u σ a b = Parisi.u τ a b := by
  funext z
  simp only [Parisi.u, ha, hb]

private theorem pairScore_congr {d : Parisi.Dim} {L : Parisi.Side}
    (x s : Parisi.Torus d L) (σ τ : Config d L) (a b : ℕ)
    (ha : σ a = τ a) (hb : σ b = τ b) :
    Parisi.Spatial.pairScore x s σ a b = Parisi.Spatial.pairScore x s τ a b := by
  have hu := u_eq_of_agree σ τ a b ha hb
  simp only [Parisi.Spatial.pairScore, Parisi.Spatial.phiDiff, Parisi.Spatial.row,
    Parisi.Spatial.raw, hu]

private theorem score_congr {d : Parisi.Dim} {L : Parisi.Side}
    (n : ℕ) (x s : Parisi.Torus d L) (σ τ : Config d L)
    (h : ∀ i < n + 2, σ i = τ i) :
    Parisi.Spatial.score n x s σ = Parisi.Spatial.score n x s τ := by
  have hp : ∀ a b, a < n + 2 → b < n + 2 →
      Parisi.Spatial.pairScore x s σ a b = Parisi.Spatial.pairScore x s τ a b :=
    fun a b ha hb => pairScore_congr x s σ τ a b (h a ha) (h b hb)
  have h1 : ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s σ a b =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s τ a b :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha =>
      hp a b (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (by have := Finset.mem_range.mp hb; omega)
  have h2 : ∑ a ∈ Finset.range n, Parisi.Spatial.pairScore x s σ a n =
      ∑ a ∈ Finset.range n, Parisi.Spatial.pairScore x s τ a n :=
    Finset.sum_congr rfl fun a ha =>
      hp a n (by have := Finset.mem_range.mp ha; omega) (by omega)
  have h3 : Parisi.Spatial.pairScore x s σ n (n + 1) = Parisi.Spatial.pairScore x s τ n (n + 1) :=
    hp n (n + 1) (by omega) (by omega)
  simp only [Parisi.Spatial.score]
  rw [h1, h2, h3]

public theorem XsScoreSlots : Parisi.XsScoreSlotsStatement := by
  intro d L x s n U hU σ τ hστ
  have hn : ∀ i < n, σ i = τ i := fun i hi => hστ i (by omega)
  have hU' : U σ = U τ := hU σ τ hn
  have hS : Parisi.Spatial.score n x s σ = Parisi.Spatial.score n x s τ :=
    score_congr n x s σ τ hστ
  show U σ * Parisi.Spatial.score n x s σ = U τ * Parisi.Spatial.score n x s τ
  rw [hU', hS]

end Parisi.ExchangeScore.Proofs
