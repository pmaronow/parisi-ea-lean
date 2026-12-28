module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial

private lemma u_congr_of_eq {d : Dim} {L : Side} (σ τ : Config d L) (a b : ℕ)
    (ha : σ a = τ a) (hb : σ b = τ b) : Parisi.u σ a b = Parisi.u τ a b := by
  funext x
  simp only [Parisi.u, ha, hb]

private lemma pairScore_congr {d : Dim} {L : Side} (x s : Torus d L) (σ τ : Config d L)
    (a b : ℕ) (ha : σ a = τ a) (hb : σ b = τ b) :
    pairScore x s σ a b = pairScore x s τ a b := by
  have hu := u_congr_of_eq σ τ a b ha hb
  simp only [pairScore, phiDiff, row, raw, hu]

private lemma score_congr {d : Dim} {L : Side} (n : ℕ) (x s : Torus d L)
    (σ τ : Config d L) (h : ∀ i < n + 2, σ i = τ i) :
    score n x s σ = score n x s τ := by
  have hp : ∀ a b, a < n + 2 → b < n + 2 →
      pairScore x s σ a b = pairScore x s τ a b :=
    fun a b ha hb => pairScore_congr x s σ τ a b (h a ha) (h b hb)
  have h1 : ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, pairScore x s σ a b =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, pairScore x s τ a b :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha =>
      hp a b (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (by have := Finset.mem_range.mp hb; omega)
  have h2 : ∑ a ∈ Finset.range n, pairScore x s σ a n =
      ∑ a ∈ Finset.range n, pairScore x s τ a n :=
    Finset.sum_congr rfl fun a ha =>
      hp a n (by have := Finset.mem_range.mp ha; omega) (by omega)
  have h3 : pairScore x s σ n (n + 1) = pairScore x s τ n (n + 1) :=
    hp n (n + 1) (by omega) (by omega)
  unfold score
  rw [h1, h2, h3]

public theorem TayJScoreFirst : Parisi.TayJScoreFirstStatement := by
  intro d L n x s U hU σ τ h
  have hU' : U σ = U τ := hU σ τ fun i hi => h i (by omega)
  show U σ * score n x s σ = U τ * score n x s τ
  rw [hU', score_congr n x s σ τ h]

end Parisi.TaylorExpansion.Proofs
