module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private theorem tayC_dist_eq_radius {d : Dim} {L : Side}
    (hGD : GraphDistance (torusDist (d := d) (L := L)))
    (htr : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (x y : Torus d L) : torusDist x y = radius (x - y) := by
  have h0 : y + -y = 0 := by abel
  have h1 := htr x y (-y)
  rw [h0, ← sub_eq_add_neg] at h1
  unfold radius
  rw [hGD.2.1 0 (x - y)]
  exact h1.symm

private theorem tayC_radius_le_add {d : Dim} {L : Side}
    (hGD : GraphDistance (torusDist (d := d) (L := L)))
    (hdist : ∀ x y : Torus d L, torusDist x y = radius (x - y))
    (x y : Torus d L) : radius x ≤ radius (x + y) + radius y := by
  have t := hGD.2.2.1 0 (x + y) x
  rw [hdist (x + y) x] at t
  have e : x + y - x = y := by abel
  rw [e] at t
  exact t

private theorem tayC_radius_add_le {d : Dim} {L : Side}
    (hGD : GraphDistance (torusDist (d := d) (L := L)))
    (hdist : ∀ x y : Torus d L, torusDist x y = radius (x - y))
    (x y : Torus d L) : radius (x + y) ≤ radius x + radius y := by
  have t := hGD.2.2.1 0 x (x + y)
  rw [hGD.2.1 x (x + y), hdist (x + y) x] at t
  have e : x + y - x = y := by abel
  rw [e] at t
  exact t

public theorem TayCGeometry : Parisi.TayCGeometryStatement := by
  unfold Parisi.TayCGeometryStatement
  intro hG d L B b s R hB hb hs h hh
  obtain ⟨hGD, -, -, -, htr, -, -, -⟩ := (hG d).2.2 L
  have hdist := tayC_dist_eq_radius hGD htr
  have hnp : ∀ x ∈ B, radius x ≤ 3 := hB
  simp only [Parisi.tayCOffsets, Finset.mem_filter, Finset.mem_univ, true_and] at hh
  have t1 := tayC_radius_le_add hGD hdist h b
  have t2 := tayC_radius_add_le hGD hdist (h + b) s
  have t3 := tayC_radius_le_add hGD hdist (h + b) s
  rcases hh with hA | hA
  · have h3 := hnp _ hA
    omega
  · have h3 := hnp _ hA
    omega

end Parisi.TaylorExpansion.Proofs
