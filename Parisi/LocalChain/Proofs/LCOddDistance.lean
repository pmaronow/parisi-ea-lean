module
public import Parisi.LocalChain.Statements.Odd

namespace Parisi.LocalChain.Proofs

private theorem lcOddTorusTriangle {G : Type} [AddCommGroup G] (D : G → G → ℕ)
    (hD : Parisi.GraphDistance D) (ht : ∀ x y z : G, D (x + z) (y + z) = D x y)
    (x y : G) : D 0 (x - y) ≤ D 0 x + D 0 y := by
  unfold Parisi.GraphDistance at hD
  obtain ⟨-, hsymm, htri, -⟩ := hD

  have e1 := ht x (x - y) (-x)
  have h1 : x + -x = 0 := by abel
  have h2 : x - y + -x = -y := by abel
  rw [h1, h2] at e1

  have e2 := ht 0 (-y) y
  have h3 : (0 : G) + y = y := by abel
  have h4 : -y + y = 0 := by abel
  rw [h3, h4] at e2

  have hB : D x (x - y) = D 0 y := e1.symm.trans (e2.symm.trans (hsymm y 0))
  have h := htri 0 x (x - y)
  rw [hB] at h
  exact h

private theorem lcOddTorusFacts (hG : Parisi.Contracts.GeometryStatement) (d : Parisi.Dim)
    (L : Parisi.Side) :
    Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L)) ∧
      ∀ x y z : Parisi.Torus d L,
        Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y :=
  ⟨((hG d).2.2 L).1, ((hG d).2.2 L).2.2.2.2.1⟩

public theorem LCOddDistance : Parisi.LCOddDistanceStatement := by
  unfold Parisi.LCOddDistanceStatement
  intro hG d L x y
  obtain ⟨hD, htr⟩ := lcOddTorusFacts hG d L
  unfold Parisi.Spatial.radius
  exact lcOddTorusTriangle (Parisi.torusDist (d := d) (L := L)) hD htr x y

end Parisi.LocalChain.Proofs

public theorem Parisi.LCOddDistance : Parisi.LCOddDistanceStatement :=
  Parisi.LocalChain.Proofs.LCOddDistance
