module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

open Parisi

private theorem unit_zero_coord (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.Spatial.unit d L ⟨0, d.property⟩ = 1 := by
  unfold Parisi.Spatial.unit Parisi.axis
  simp

private theorem avoid_core (d : Parisi.Dim) (L : Parisi.Side) (m : ℕ)
    (q : Fin m → Parisi.Axis d)
    (S : Fin m → Finset (Parisi.Torus d L)) (W : Finset (Parisi.Torus d L))
    (hL : (1 : ZMod L.val) ≠ 0)
    (hW : ∀ w ∈ W, w ≠ 0 ∧ w ⟨0, d.property⟩ = 0 ∧ ∀ j, w (q j) = 0)
    (hS : ∀ j, ∀ x ∈ S j, x ⟨0, d.property⟩ = 0 ∧ x (q j) = 1) :
    Disjoint W (Parisi.sgPins S) := by
  rw [Finset.disjoint_left]
  intro w hwW hwP
  obtain ⟨hw0, hwc, hwq⟩ := hW w hwW
  have hP : w ∈ insert (0 : Parisi.Torus d L)
      (insert (Parisi.Spatial.unit d L)
        (Finset.univ.biUnion S ∪
          (Finset.univ.biUnion S).image (fun x => Parisi.Spatial.unit d L - x))) := hwP
  rcases Finset.mem_insert.mp hP with h0 | hP1
  · exact hw0 h0
  rcases Finset.mem_insert.mp hP1 with hu | hP2
  ·
    rw [hu, unit_zero_coord] at hwc
    exact hL hwc
  rcases Finset.mem_union.mp hP2 with hU | hI
  ·
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hU
    have h1 : w (q j) = 1 := (hS j w hj).2
    have h2 : w (q j) = 0 := hwq j
    exact hL (h1.symm.trans h2)
  ·
    obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp hI
    have hxw' : Parisi.Spatial.unit d L - x = w := hxw
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    subst hxw'
    have h1 : (Parisi.Spatial.unit d L - x) ⟨0, d.property⟩ = 1 - 0 := by
      rw [Pi.sub_apply, unit_zero_coord, (hS j x hxj).1]
    rw [h1] at hwc
    exact hL (by simpa using hwc)

public theorem sgAvoid : Parisi.sgAvoidStatement := by
  unfold Parisi.sgAvoidStatement
  intro d L m q S W hL hW hS
  exact avoid_core d L m q S W hL hW hS

end Parisi.StarGeometry.Proofs
