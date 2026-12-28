module
public import Parisi.SwapRemainder.Statements.Score

namespace Parisi.SwapRemainder.Proofs

private theorem pairScore_congr {d : Dim} {L : Side} (x s : Torus d L)
    (σ τ : Parisi.Spatial.Config d L)
    (a b : ℕ) (ha : σ a = τ a) (hb : σ b = τ b) :
    Parisi.Spatial.pairScore x s σ a b = Parisi.Spatial.pairScore x s τ a b := by
  have hu : Parisi.u σ a b = Parisi.u τ a b := by
    funext y
    simp only [Parisi.u, ha, hb]
  simp only [Parisi.Spatial.pairScore, Parisi.Spatial.phiDiff, Parisi.Spatial.row,
    Parisi.Spatial.raw, hu]

private theorem score_congr {d : Dim} {L : Side} (h : ℕ) (x s : Torus d L)
    (σ τ : Parisi.Spatial.Config d L) (hst : ∀ i < h + 2, σ i = τ i) :
    Parisi.Spatial.score h x s σ = Parisi.Spatial.score h x s τ := by
  have hp : ∀ a b, a < h + 2 → b < h + 2 →
      Parisi.Spatial.pairScore x s σ a b = Parisi.Spatial.pairScore x s τ a b :=
    fun a b ha hb => pairScore_congr x s σ τ a b (hst a ha) (hst b hb)
  have h1 : (∑ b ∈ Finset.range h, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s σ a b) =
      ∑ b ∈ Finset.range h, ∑ a ∈ Finset.range b, Parisi.Spatial.pairScore x s τ a b :=
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha =>
      hp a b (by have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (by have := Finset.mem_range.mp hb; omega)
  have h2 : (∑ a ∈ Finset.range h, Parisi.Spatial.pairScore x s σ a h) =
      ∑ a ∈ Finset.range h, Parisi.Spatial.pairScore x s τ a h :=
    Finset.sum_congr rfl fun a ha =>
      hp a h (by have := Finset.mem_range.mp ha; omega) (by omega)
  have h3 : Parisi.Spatial.pairScore x s σ h (h + 1) = Parisi.Spatial.pairScore x s τ h (h + 1) :=
    hp h (h + 1) (by omega) (by omega)
  simp only [Parisi.Spatial.score]
  rw [h1, h2, h3]

public theorem SRScoreSupport : Parisi.SRScoreSupportStatement := by
  intro d L n j x s U hU σ τ hστ
  have hU' : U σ = U τ := hU σ τ (fun i hi => hστ i (by omega))
  show U σ * ∏ r ∈ Finset.range j, Parisi.Spatial.score (n + 2 * r) x s σ =
    U τ * ∏ r ∈ Finset.range j, Parisi.Spatial.score (n + 2 * r) x s τ
  rw [hU']
  congr 1
  refine Finset.prod_congr rfl fun r hr => ?_
  have hr' : r < j := Finset.mem_range.mp hr
  exact score_congr (n + 2 * r) x s σ τ (fun i hi => hστ i (by omega))

end Parisi.SwapRemainder.Proofs
