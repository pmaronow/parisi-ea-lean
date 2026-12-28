module
public import Parisi.PinSeries.Statements.Derivatives

namespace Parisi.PinSeries.Proofs

private lemma u_congr_of_slots {d : Dim} {L : Side} (σ τ : Parisi.Spatial.Config d L) (a b : ℕ)
    (hA : σ a = τ a) (hB : σ b = τ b) :
    Parisi.u σ a b = Parisi.u τ a b := by
  funext z
  simp only [Parisi.u, hA, hB]

private lemma pairScore_congr_of_slots {d : Dim} {L : Side} (x s : Torus d L)
    (σ τ : Parisi.Spatial.Config d L) (a b : ℕ) (hA : σ a = τ a) (hB : σ b = τ b) :
    Parisi.Spatial.pairScore x s σ a b = Parisi.Spatial.pairScore x s τ a b := by
  have hu : Parisi.u σ a b = Parisi.u τ a b := u_congr_of_slots σ τ a b hA hB
  simp only [Parisi.Spatial.pairScore, Parisi.Spatial.row, Parisi.Spatial.raw,
    Parisi.Spatial.phiDiff, hu]

private lemma score_congr_of_slots {d : Dim} {L : Side} (x s : Torus d L) (n : ℕ)
    (σ τ : Parisi.Spatial.Config d L) (h : ∀ i < n + 2, σ i = τ i) :
    Parisi.Spatial.score n x s σ = Parisi.Spatial.score n x s τ := by
  have hp : ∀ a b, a < n + 2 → b < n + 2 →
      Parisi.Spatial.pairScore x s σ a b = Parisi.Spatial.pairScore x s τ a b :=
    fun a b ha hb => pairScore_congr_of_slots x s σ τ a b (h a ha) (h b hb)
  have h1 : (∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s σ a b) =
      ∑ b ∈ Finset.range n, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s τ a b :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha =>
      hp a b (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (by have := Finset.mem_range.mp hb; omega)
  have h2 : (∑ a ∈ Finset.range n, Parisi.Spatial.pairScore x s σ a n) =
      ∑ a ∈ Finset.range n, Parisi.Spatial.pairScore x s τ a n :=
    Finset.sum_congr rfl fun a ha =>
      hp a n (by have := Finset.mem_range.mp ha; omega) (by omega)
  have h3 : Parisi.Spatial.pairScore x s σ n (n + 1) = Parisi.Spatial.pairScore x s τ n (n + 1) :=
    hp n (n + 1) (by omega) (by omega)
  simp only [Parisi.Spatial.score]
  rw [h1, h2, h3]

public theorem PsDScoreFirst : Parisi.PsDScoreFirstStatement := by
  intro d L x s n U hU σ τ h
  have hσ : U σ = U τ := hU σ τ fun i hi => h i (by omega)
  have hs : Parisi.Spatial.score n x s σ = Parisi.Spatial.score n x s τ :=
    score_congr_of_slots x s n σ τ h
  show U σ * Parisi.Spatial.score n x s σ = U τ * Parisi.Spatial.score n x s τ
  rw [hσ, hs]

end Parisi.PinSeries.Proofs
