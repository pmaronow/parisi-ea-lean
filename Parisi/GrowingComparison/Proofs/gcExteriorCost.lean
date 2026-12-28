module
public import Parisi.GrowingComparison.Statements.High

namespace Parisi.GrowingComparison.Proofs

private theorem gcExteriorCost_swappedProfile_zero {d : Parisi.Dim} {L : Parisi.Side}
    (s : Parisi.Torus d L) :
    Parisi.Spatial.swappedProfile (0 : Parisi.Torus d L) s 0 = Parisi.torusK d L := by
  funext z w
  simp [Parisi.Spatial.swappedProfile]

private theorem gcExteriorCost_along_zero {d : Parisi.Dim} {L : Parisi.Side}
    (p : Parisi.Parameters) (i : Parisi.Spatial.System)
    (B : Finset (Parisi.Torus d L)) (s : Parisi.Torus d L) (F : Parisi.Spatial.Test d L) :
    Parisi.Spatial.along p i B 0 s F 0 = Parisi.Spatial.expect p i B F := by
  unfold Parisi.Spatial.along Parisi.Spatial.expect
  rw [gcExteriorCost_swappedProfile_zero]

private theorem gcExteriorCost_pinCost_pos (U : ℝ) (b : ℕ) :
    0 < Parisi.Spatial.pinCost U b 2 0 := by
  unfold Parisi.Spatial.pinCost
  exact Real.exp_pos _

public theorem gcExteriorCost : Parisi.gcExteriorCostStatement := by
  unfold Parisi.gcExteriorCostStatement
  intro p d L i B U F hpin hu hel
  unfold Parisi.Spatial.pinLaw at hpin
  obtain ⟨h1, h2⟩ :=
    (hpin 2 F (by norm_num) hel.1 0 (Parisi.Spatial.unit d L) hu 0
      (Set.left_mem_Icc.mpr zero_le_one)).2.1 hel
  simp only [gcExteriorCost_along_zero] at h1 h2
  have hpos := gcExteriorCost_pinCost_pos U B.card
  exact ⟨h2, (inv_mul_le_iff₀ hpos).mp h1⟩

end Parisi.GrowingComparison.Proofs
