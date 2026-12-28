module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

open Parisi

private theorem sg_mem_neighbors_iff (h : Parisi.Contracts.GeometryStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (x z : Parisi.Torus d L) :
    z ∈ (Parisi.neighbors x).val ↔ Parisi.torusDist x z = 1 :=
  (((h d).2.2 L).2.2.2.1 x).2 z

private theorem sg_weight_eq_zero (h : Parisi.Contracts.GeometryStatement)
    (d : Parisi.Dim) (L : Parisi.Side) (z : Parisi.Torus d L)
    (hz : z ∉ Parisi.sgNeighbors d L) : Parisi.sgWeight z = 0 := by
  have h0 : Parisi.torusDist (0 : Parisi.Torus d L) z ≠ 1 := by
    intro e
    apply hz
    unfold Parisi.sgNeighbors
    exact Finset.mem_union_left _ ((sg_mem_neighbors_iff h d L 0 z).2 e)
  have h1 : Parisi.torusDist (Parisi.Spatial.unit d L) z ≠ 1 := by
    intro e
    apply hz
    unfold Parisi.sgNeighbors
    exact Finset.mem_union_right _ ((sg_mem_neighbors_iff h d L (Parisi.Spatial.unit d L) z).2 e)
  unfold Parisi.sgWeight Parisi.torusK
  simp [h0, h1]

private theorem sg_grad_full (d : Parisi.Dim) (L : Parisi.Side) (σ : Parisi.Spatial.Config d L) :
    Parisi.Spatial.grad d L σ 0 =
      ∑ z : Parisi.Torus d L, Parisi.sgWeight z * Parisi.u σ 0 1 z := by
  simp only [Parisi.Spatial.grad, Parisi.Spatial.raw, Parisi.Spatial.diff, Parisi.Spatial.act,
    Parisi.sgWeight, zero_add]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

public theorem sgGradRow : Parisi.sgGradRowStatement := by
  unfold Parisi.sgGradRowStatement
  intro h d L σ
  rw [sg_grad_full d L σ]
  exact (Finset.sum_subset (Finset.subset_univ (Parisi.sgNeighbors d L)) fun z _ hz => by
    rw [sg_weight_eq_zero h d L z hz, zero_mul]).symm

end Parisi.StarGeometry.Proofs
