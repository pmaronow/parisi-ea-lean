module
public import Parisi.PinnedPairing.Statements.Nodes

namespace Parisi.PinnedPairing.Proofs

private theorem geo_torus {d : Parisi.Dim} {L : Parisi.Side}
    (hG : Parisi.Contracts.GeometryStatement) :
    Parisi.GraphDistance (Parisi.torusDist (d := d) (L := L)) ∧
    (∀ x y z : Parisi.Torus d L, Parisi.torusDist (x + z) (y + z) = Parisi.torusDist x y) ∧
    (∀ x y : Parisi.Torus d L, y ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x y = 1) :=
  ⟨((hG d).2.2 L).1, ((hG d).2.2 L).2.2.2.2.1, fun x y => (((hG d).2.2 L).2.2.2.1 x).2 y⟩

private theorem geo_pp (d : Parisi.Dim) (L : Parisi.Side)
    (hG : Parisi.Contracts.GeometryStatement) : Parisi.ppGeometry d L := by
  obtain ⟨hD, htrans, hnb⟩ := geo_torus (d := d) (L := L) hG
  have hzero : ∀ x y : Parisi.Torus d L, Parisi.torusDist x y = 0 ↔ x = y := hD.1
  have hsymm : ∀ x y : Parisi.Torus d L, Parisi.torusDist x y = Parisi.torusDist y x := hD.2.1
  have htri : ∀ x y z : Parisi.Torus d L,
      Parisi.torusDist x z ≤ Parisi.torusDist x y + Parisi.torusDist y z := hD.2.2.1

  have hmem : Parisi.Spatial.unit d L ∈ (Parisi.neighbors (0 : Parisi.Torus d L)).val := by
    unfold Parisi.neighbors
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨⟨0, d.property⟩, Finset.mem_univ _, ?_⟩
    show (0 : Parisi.Torus d L) + Parisi.axis (⟨0, d.property⟩ : Parisi.Axis d) =
      Parisi.Spatial.unit d L
    exact (zero_add _).trans rfl
  have hrad : Parisi.torusDist (0 : Parisi.Torus d L) (Parisi.Spatial.unit d L) = 1 :=
    (hnb 0 _).mp hmem

  have hne : Parisi.Spatial.unit d L ≠ 0 := by
    intro h
    have h0 : Parisi.torusDist (0 : Parisi.Torus d L) 0 = 0 := (hzero 0 0).mpr rfl
    rw [h, h0] at hrad
    exact Nat.zero_ne_one hrad

  have c2 : ∀ x y : Parisi.Torus d L,
      Parisi.Spatial.radius (x + y) ≤ Parisi.Spatial.radius x + Parisi.Spatial.radius y := by
    intro x y
    show Parisi.torusDist 0 (x + y) ≤ Parisi.torusDist 0 x + Parisi.torusDist 0 y
    have h1 := htri 0 x (x + y)
    have h2 : Parisi.torusDist x (x + y) = Parisi.torusDist 0 y := by
      have h := htrans 0 y x
      rw [zero_add, add_comm y x] at h
      exact h
    rw [h2] at h1
    exact h1

  have c3 : ∀ x y : Parisi.Torus d L,
      Parisi.Spatial.radius (x - y) ≤ Parisi.Spatial.radius x + Parisi.Spatial.radius y := by
    intro x y
    show Parisi.torusDist 0 (x - y) ≤ Parisi.torusDist 0 x + Parisi.torusDist 0 y
    have h2 : Parisi.torusDist 0 (x - y) = Parisi.torusDist y x := by
      have h := htrans 0 (x - y) y
      rw [zero_add, sub_add_cancel] at h
      exact h.symm
    have h3 := htri y 0 x
    rw [hsymm y 0] at h3
    rw [h2]
    omega

  have c4 : ∀ a x y : Parisi.Torus d L,
      Parisi.torusDist (a + x) (a + y) = Parisi.torusDist x y := by
    intro a x y
    rw [add_comm a x, add_comm a y]
    exact htrans x y a
  have c5 : ∀ a x y : Parisi.Torus d L,
      Parisi.torusDist (a - x) (a - y) = Parisi.torusDist x y := by
    intro a x y
    have h := htrans (a - x) (a - y) (x + y - a)
    have e1 : a - x + (x + y - a) = y := by abel
    have e2 : a - y + (x + y - a) = x := by abel
    rw [e1, e2] at h
    rw [← h]
    exact hsymm y x
  unfold Parisi.ppGeometry
  exact ⟨⟨hne, hrad⟩, c2, c3, c4, c5⟩

public theorem ppGeometryProof : Parisi.ppGeometryStatement := by
  unfold Parisi.ppGeometryStatement
  exact fun hG d L => geo_pp d L hG

end Parisi.PinnedPairing.Proofs
