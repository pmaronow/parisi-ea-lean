module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

private theorem u_flip_eq {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (a y : Parisi.Torus d L) (i j : ℕ) :
    Parisi.u (Parisi.Spatial.flipped σ a) i j y = Parisi.u σ i j (a - y) :=
  rfl

private theorem phiDiff_flip_neg {d : Parisi.Dim} {L : Parisi.Side}
    (σ : Parisi.Spatial.Config d L) (x : Parisi.Torus d L) :
    Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1
        (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x
      = -Parisi.Spatial.phiDiff (Parisi.Spatial.unit d L) 0 1 σ x := by
  have h1 : x + x + Parisi.Spatial.unit d L - x = x + Parisi.Spatial.unit d L := by abel
  have h2 : x + x + Parisi.Spatial.unit d L - (x + Parisi.Spatial.unit d L) = x := by abel
  show Parisi.u (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) 0 1 x
      - Parisi.u (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) 0 1
          (x + Parisi.Spatial.unit d L)
      = -(Parisi.u σ 0 1 x - Parisi.u σ 0 1 (x + Parisi.Spatial.unit d L))
  rw [u_flip_eq, u_flip_eq, h1, h2]
  ring

public theorem gcParity : Parisi.gcParityStatement := by
  intro d L F hF
  unfold Parisi.Spatial.IsOdd
  intro σ x
  have h1 := hF (Parisi.Spatial.flipped σ (x + x + Parisi.Spatial.unit d L)) x
  have h2 := hF σ x
  rw [phiDiff_flip_neg] at h1
  linarith

end Parisi.GrowingComparison.Proofs
