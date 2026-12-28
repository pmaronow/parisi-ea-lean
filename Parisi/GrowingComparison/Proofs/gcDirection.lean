module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

private theorem gcDir_radius_zero (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.Spatial.radius (0 : Parisi.Torus d L) = 0 := by
  simp [Parisi.Spatial.radius, Parisi.torusDist]

private theorem gcDir_unit_mem (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.Spatial.unit d L ∈ (Parisi.neighbors (0 : Parisi.Torus d L)).val := by
  have h : (0 : Parisi.Torus d L)
      + Parisi.axis (R := ZMod L.val) (⟨0, d.property⟩ : Parisi.Axis d)
      = Parisi.Spatial.unit d L := by
    simp [Parisi.Spatial.unit]
  rw [← h]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private theorem gcDir_unit_dist (hG : Parisi.Contracts.GeometryStatement)
    (d : Parisi.Dim) (L : Parisi.Side) :
    Parisi.torusDist (0 : Parisi.Torus d L) (Parisi.Spatial.unit d L) = 1 :=
  ((((hG d).2.2 L).2.2.2.1 0).2 (Parisi.Spatial.unit d L)).mp (gcDir_unit_mem d L)

public theorem gcDirection : Parisi.gcDirectionStatement := by
  unfold Parisi.gcDirectionStatement
  intro hG d L
  unfold Parisi.gcDirection
  have h1 : Parisi.torusDist (0 : Parisi.Torus d L) (Parisi.Spatial.unit d L) = 1 :=
    gcDir_unit_dist hG d L
  have h00 : Parisi.torusDist (0 : Parisi.Torus d L) 0 = 0 := gcDir_radius_zero d L
  refine ⟨gcDir_radius_zero d L, h1, ?_⟩
  intro h0
  rw [h0, h00] at h1
  omega

end Parisi.GrowingComparison.Proofs
