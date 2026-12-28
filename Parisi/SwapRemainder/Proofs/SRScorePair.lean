module
public import Parisi.SwapRemainder.Statements.Score

@[expose] public section
noncomputable section

namespace Parisi.SwapRemainder.Proofs

private def pairRowPower {d : Parisi.Dim} {L : Parisi.Side} (m : ℕ) (x s : Parisi.Torus d L)
    (p q : Parisi.Spin (Parisi.Torus d L)) : ℝ :=
  |Parisi.Spatial.diff s (Parisi.Spatial.act (Parisi.torusK d L)
      (fun z => Parisi.sign (p z) * Parisi.sign (q z))) x
    + Parisi.torusK d L 0 s * Parisi.Spatial.diff s
      (fun z => Parisi.sign (p z) * Parisi.sign (q z)) x| ^ (2 * m)

private lemma sRScorePower_eq {d : Parisi.Dim} {L : Parisi.Side} (m : ℕ)
    (x s : Parisi.Torus d L) (a a' : ℕ) (σ : Parisi.Spatial.Config d L) :
    Parisi.sRScorePower m x s a a' σ =
      pairRowPower m x s (σ a) (σ a') := by
  rfl

private lemma sRScorePower_first {d : Parisi.Dim} {L : Parisi.Side} (m H : ℕ)
    (x s : Parisi.Torus d L) (a a' : ℕ) (ha : a < a') (haH : a' < H) :
    Parisi.Spatial.First H (Parisi.sRScorePower m x s a a') := by
  intro σ τ hστ
  have h1 : σ a = τ a := hστ a (lt_trans ha haH)
  have h2 : σ a' = τ a' := hστ a' haH
  rw [sRScorePower_eq, sRScorePower_eq, h1, h2]

private lemma sRScorePower_pair {d : Parisi.Dim} {L : Parisi.Side} (m : ℕ)
    (x s : Parisi.Torus d L) (a a' : ℕ) (ha : a ≠ a') (E : Parisi.Spatial.Test d L → ℝ)
    (hE : Parisi.sRPair E) :
    E (Parisi.sRScorePower m x s a a') =
      E (Parisi.sRScorePower m x s 0 1) := by
  have h1 : Parisi.sRScorePower m x s a a' =
      fun σ => pairRowPower m x s (σ a) (σ a') :=
    funext (sRScorePower_eq m x s a a')
  have h0 : Parisi.sRScorePower m x s 0 1 =
      fun σ => pairRowPower m x s (σ 0) (σ 1) :=
    funext (sRScorePower_eq m x s 0 1)
  rw [h1, h0]
  exact hE a a' ha (pairRowPower m x s)

public theorem SRScorePair : Parisi.SRScorePairStatement := by
  intro d L m H x s a a' ha haH
  exact ⟨sRScorePower_first m H x s a a' ha haH,
    fun E hE => sRScorePower_pair m x s a a' (ne_of_lt ha) E hE⟩

end Parisi.SwapRemainder.Proofs
