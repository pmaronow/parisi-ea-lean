module
public import Parisi.TaylorExpansion.Statements.Jets

namespace Parisi.TaylorExpansion.Proofs

private theorem tayJScale_first {d : Dim} {L : Side} (N : ℕ) (t : ℝ) (V : Spatial.Test d L)
    (hV : Spatial.First N V) : Spatial.First N (t • V) := by
  intro σ τ h
  simp only [Pi.smul_apply, smul_eq_mul, hV σ τ h]

private theorem tayJScale_expect {d : Dim} {L : Side} (p : Parameters) (i : Spatial.System)
    (B : Finset (Torus d L)) (N : ℕ) (E : Spatial.Test d L →ₗ[ℝ] ℝ)
    (hE : ∀ F : Spatial.Test d L, Spatial.First N F → E F = Spatial.expect p i B F)
    (t : ℝ) (V : Spatial.Test d L) (hV : Spatial.First N V) :
    Spatial.expect p i B (t • V) = t * Spatial.expect p i B V := by
  rw [← hE _ (tayJScale_first N t V hV), ← hE _ hV, map_smul, smul_eq_mul]

public theorem TayJScaleStep : Parisi.TayJScaleStepStatement := by
  unfold Parisi.TayJScaleStepStatement
  intro p d L hlin i B x s n j U hF
  obtain ⟨E, hE, -⟩ := hlin i B (n + 2 + 2 * j)

  have hsucc : (fun σ => U σ * tayJPower p.t x s (j + 1) n σ) =
      p.t • (fun σ => U σ * Spatial.score n x s σ * tayJPower p.t x s j (n + 2) σ) := by
    funext σ
    simp only [tayJPower, Pi.smul_apply, smul_eq_mul]
    ring
  have hN : n + 2 * (j + 1) = n + 2 + 2 * j := by omega
  refine ⟨?_, ?_⟩
  · rw [hsucc, hN]
    exact tayJScale_first _ _ _ hF
  · rw [hsucc]
    exact (tayJScale_expect p i B (n + 2 + 2 * j) E hE p.t _ hF).symm

end Parisi.TaylorExpansion.Proofs
