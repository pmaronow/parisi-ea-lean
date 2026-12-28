module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem sgNear_reflect_le {d : Dim} {L : Side}
    (htrans : ∀ x y z : Parisi.Torus d L, Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y)
    (hsymm : ∀ x y : Parisi.Torus d L, Parisi.torusDist x y = Parisi.torusDist y x)
    (htri : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z)
    (hu : Parisi.torusDist 0 (Parisi.Spatial.unit d L) ≤ 1)
    (y : Parisi.Torus d L) (hy : Parisi.torusDist 0 y ≤ 2) :
    Parisi.torusDist 0 (Parisi.Spatial.unit d L - y) ≤ 3 := by
  have h1 : Parisi.torusDist 0 (Parisi.Spatial.unit d L - y)
      = Parisi.torusDist y (Parisi.Spatial.unit d L) := by
    have h := htrans 0 (Parisi.Spatial.unit d L - y) y
    rw [zero_add, sub_add_cancel] at h
    exact h.symm
  have h2 := htri y 0 (Parisi.Spatial.unit d L)
  have h3 := hsymm y 0
  rw [h1]
  omega

public theorem sgNear : Parisi.sgNearStatement := by
  unfold Parisi.sgNearStatement
  intro hG d L m S hS
  have hGL := (hG d).2.2 L
  have hD := hGL.1
  have hsymm : ∀ x y : Parisi.Torus d L, Parisi.torusDist x y = Parisi.torusDist y x := hD.2.1
  have htri : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z := hD.2.2.1
  have htrans := hGL.2.2.2.2.1
  have hzero : Parisi.torusDist 0 (0 : Parisi.Torus d L) = 0 := (hD.1 0 0).2 rfl
  have hmem : Parisi.Spatial.unit d L ∈ (Parisi.neighbors (0 : Parisi.Torus d L)).val := by
    refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨0, d.property⟩, Finset.mem_univ _, ?_⟩)
    simp [Parisi.Spatial.unit]
  have hu : Parisi.torusDist 0 (Parisi.Spatial.unit d L) ≤ 1 :=
    (((hGL.2.2.2.1 0).2 (Parisi.Spatial.unit d L)).1 hmem).le
  unfold Parisi.Spatial.nearPins
  intro x hx
  simp only [Parisi.sgPins, Finset.mem_insert, Finset.mem_union] at hx
  rcases hx with rfl | rfl | hxU | hxI
  · show Parisi.torusDist 0 0 ≤ 3
    have := hzero
    omega
  · show Parisi.torusDist 0 (Parisi.Spatial.unit d L) ≤ 3
    omega
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hxU
    have h := hS j x hj
    unfold Parisi.Spatial.radius at h ⊢
    omega
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxI
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hy
    have h := hS j y hj
    unfold Parisi.Spatial.radius at h ⊢
    exact sgNear_reflect_le htrans hsymm htri hu y h

end Parisi.StarGeometry.Proofs
