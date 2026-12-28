module
public import Parisi.ComparisonRecursion.Statements.Words

namespace Parisi.ComparisonRecursion.Proofs

private lemma torusK_zero_abs_le (d : Parisi.Dim) (L : Parisi.Side) (s : Parisi.Torus d L) :
    |Parisi.torusK d L 0 s| ≤ 1 / 2 := by
  unfold Parisi.torusK
  have hd : (1 : ℝ) ≤ ((d.val : ℕ) : ℝ) := Nat.one_le_cast.mpr d.pos
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    have h2 : (2 : ℝ) ≤ 2 * ((d.val : ℕ) : ℝ) := by linarith
    have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2
    simpa only [one_div] using h3
  · norm_num

private lemma row_eq (d : Parisi.Dim) (L : Parisi.Side) (s b : Parisi.Torus d L)
    (a a' : ℕ) (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.row s a a' σ b =
      (Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') b
        + (-1 : ℝ) * Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') (b + s))
        + Parisi.torusK d L 0 s * Parisi.Spatial.phiDiff s a a' σ b := by
  simp only [Parisi.Spatial.row, Parisi.Spatial.raw, Parisi.Spatial.diff]
  ring

public theorem CRRowBuild : Parisi.CRRowBuildStatement := by
  intro hNeighbor hPhi hLin hPad d L hgeo n R a a' B b s hmove ha ha'
  have hb : Parisi.Spatial.radius b ≤ R := hmove.rb
  have hbs : Parisi.Spatial.radius (b + s) ≤ R := hmove.rw
  have hN1 : Parisi.crRep n 1 (R + 1) 1
      (fun σ => Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') b) :=
    hNeighbor hgeo d L n R a a' b ha ha' hb
  have hN2 : Parisi.crRep n 1 (R + 1) 1
      (fun σ => Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') (b + s)) :=
    hNeighbor hgeo d L n R a a' (b + s) ha ha' hbs
  have hP : Parisi.crRep n 1 (R + 1) 2
      (fun σ => Parisi.Spatial.phiDiff s a a' σ b) :=
    hPad d L _ n 1 R n 1 (R + 1) 2 2 (hPhi d L n R a a' b s ha ha' hb hbs).1
      (le_refl n) (le_refl 1) (Nat.le_succ R) (le_refl (2 : ℝ))
  have hL1 := hLin d L n 1 (R + 1) _ _ 1 1 (-1) hN1 hN2
  have hL2 := hLin d L n 1 (R + 1) _ _ (1 + |(-1 : ℝ)| * 1) 2 (Parisi.torusK d L 0 s) hL1 hP
  have hmass : (1 + |(-1 : ℝ)| * 1) + |Parisi.torusK d L 0 s| * 2 ≤ 4 := by
    have hK := torusK_zero_abs_le d L s
    have h1 : |(-1 : ℝ)| = 1 := by norm_num
    rw [h1]
    linarith
  have key : (fun σ => Parisi.Spatial.row s a a' σ b) =
      (fun σ => (Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') b
        + (-1 : ℝ) * Parisi.Spatial.act (Parisi.torusK d L) (Parisi.u σ a a') (b + s))
        + Parisi.torusK d L 0 s * Parisi.Spatial.phiDiff s a a' σ b) :=
    funext fun σ => row_eq d L s b a a' σ
  rw [key]
  exact hPad d L _ n 1 (R + 1) n 1 (R + 1) _ 4 hL2 (le_refl n) (le_refl 1) (le_refl (R + 1)) hmass

end Parisi.ComparisonRecursion.Proofs
