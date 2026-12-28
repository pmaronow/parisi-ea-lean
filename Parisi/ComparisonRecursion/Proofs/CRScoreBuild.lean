module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

private theorem mem_crPairs_bounds {k : ℕ} {z : ℕ × ℕ} (hz : z ∈ Parisi.crPairs k) :
    z.2 < z.1 ∧ z.1 < k := by
  have hz1 := Finset.mem_filter.mp (show z ∈ (Parisi.crPairs k) from hz)
  have hz2 := Finset.mem_product.mp hz1.1
  exact ⟨hz1.2, Finset.mem_range.mp hz2.1⟩

public theorem CRScoreBuild : Parisi.CRScoreBuildStatement := by
  unfold Parisi.CRScoreBuildStatement
  intro hLin hSum hMul hPhi hRow hPairs hScoreId hCoeff
  unfold Parisi.CRScoreRepStatement
  intro p d L hGeo n m k R B b s hmove hk
  have hb : Parisi.Spatial.radius b ≤ R := hmove.rb
  have hbs : Parisi.Spatial.radius (b + s) ≤ R := hmove.rw

  have hf : ∀ z ∈ Parisi.crPairs (k+2),
      Parisi.crRep (k+2) 2 (R+1) 8
        (fun σ => Parisi.Spatial.phiDiff s z.2 z.1 σ b * Parisi.Spatial.row s z.2 z.1 σ b) := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_crPairs_bounds hz
    have hphi := (hPhi d L (k+2) (R+1) z.2 z.1 b s (by omega) (by omega) (by omega)
      (by omega)).1
    have hrow := hRow d L hGeo (k+2) R z.2 z.1 B b s hmove (by omega) (by omega)
    have h := hMul d L (k+2) 1 1 (R+1)
      (fun σ => Parisi.Spatial.phiDiff s z.2 z.1 σ b)
      (fun σ => Parisi.Spatial.row s z.2 z.1 σ b) 2 4 hphi hrow
    have e : (2:ℝ) * 4 = 8 := by norm_num
    rw [e] at h
    exact h

  have hcoeff := hCoeff hPairs p n m k hk
  have hsum := hSum hLin d L (k+2) 2 (R+1) 8 (Parisi.crM p n m / 8) (by norm_num)
    (ℕ × ℕ) (Parisi.crPairs (k+2))
    (fun z σ => Parisi.Spatial.phiDiff s z.2 z.1 σ b * Parisi.Spatial.row s z.2 z.1 σ b)
    (fun z => Parisi.crCoeff p k z) hf hcoeff
  have hcrM : Parisi.crM p n m / 8 * 8 = Parisi.crM p n m := by ring
  rw [hcrM] at hsum
  have hEq : (fun σ => p.t * Parisi.Spatial.score k b s σ) =
      (fun σ => ∑ z ∈ Parisi.crPairs (k+2),
        Parisi.crCoeff p k z *
          (Parisi.Spatial.phiDiff s z.2 z.1 σ b * Parisi.Spatial.row s z.2 z.1 σ b)) :=
    funext fun σ => hScoreId hPairs p d L k b s σ
  rw [hEq]
  exact hsum

end Parisi.ComparisonRecursion.Proofs
