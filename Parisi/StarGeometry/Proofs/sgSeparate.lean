module
public import Parisi.StarGeometry.Statements.Design

namespace Parisi.StarGeometry.Proofs

private theorem sgSeparate_lt (d : Dim) (L : Side) (m : ℕ) (q : Fin m → Axis d)
    (S : Fin m → Finset (Torus d L)) (hL : (1 : ZMod L.val) ≠ 0)
    (hS : ∀ j, ∀ x ∈ S j, x (q j) = 1 ∧ ∀ i < j, x (q i) = 0)
    (j l : Fin m) (hjl : j < l) (x : Torus d L) (hxj : x ∈ S j) (hxl : x ∈ S l) : False := by
  have h1 : x (q j) = 1 := (hS j x hxj).1
  have h0 : x (q j) = 0 := (hS l x hxl).2 j hjl
  exact hL (h1.symm.trans h0)

public theorem sgSeparate : Parisi.sgSeparateStatement := by
  intro d L m q S hL hS j l hjl
  rw [Finset.disjoint_left]
  intro x hxj hxl
  rcases lt_or_gt_of_ne hjl with h | h
  · exact sgSeparate_lt d L m q S hL hS j l h x hxj hxl
  · exact sgSeparate_lt d L m q S hL hS l j h x hxl hxj

end Parisi.StarGeometry.Proofs
