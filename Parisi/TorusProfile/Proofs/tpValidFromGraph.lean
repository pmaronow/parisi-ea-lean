module
public import Parisi.TorusProfile.Statements.Bonds

namespace Parisi.TorusProfile.Proofs

private theorem tpK_symm (d : Parisi.Dim) (L : Parisi.Side) (x y : Parisi.Torus d L)
    (hD : Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L))) :
    Parisi.torusK d L x y = Parisi.torusK d L y x := by
  unfold Parisi.torusK
  rw [hD.2.1 x y]

private theorem tpK_nonneg (d : Parisi.Dim) (L : Parisi.Side) (x y : Parisi.Torus d L) :
    0 ≤ Parisi.torusK d L x y := by
  unfold Parisi.torusK
  split_ifs
  · positivity
  · exact le_rfl

private theorem tpK_diag (d : Parisi.Dim) (L : Parisi.Side)
    (hD : Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L))) (x : Parisi.Torus d L) :
    Parisi.torusK d L x x = 0 := by
  have h0 : Parisi.torusDist (d := d) (L := L) x x = 0 := (hD.1 x x).2 rfl
  unfold Parisi.torusK
  simp [h0]

public theorem tpValidFromGraph : Parisi.tpValidFromGraphStatement := by
  unfold Parisi.tpValidFromGraphStatement
  intro d L hD
  unfold Parisi.ValidProfile
  exact ⟨fun x y => tpK_symm d L x y hD, fun x y => tpK_nonneg d L x y,
    fun x => tpK_diag d L hD x⟩

end Parisi.TorusProfile.Proofs
