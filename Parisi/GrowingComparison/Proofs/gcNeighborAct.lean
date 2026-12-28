module
public import Parisi.GrowingComparison.Statements.Root

namespace Parisi.GrowingComparison.Proofs

open Parisi Parisi.Spatial Parisi.Contracts

private theorem gc_neighbor_act_of_geometry (hG : GeometryStatement) (d : Dim) (L : Side)
    (σ : Config d L) (x z : Torus d L) :
    act (torusK d L) (u σ 0 1) (x+z) =
      (2 * (d.val : ℝ))⁻¹ * ∑ y ∈ (neighbors z).val, u σ 0 1 (x+y) := by
  have hL := (hG d).2.2 L
  have hNb := hL.2.2.2.1
  have hTr := hL.2.2.2.2.1

  have hT : ∀ w : Torus d L, torusDist (x+z) (x+w) = torusDist z w := fun w => by
    rw [add_comm x z, add_comm x w]
    exact hTr z w x

  have hFilt : (Finset.univ.filter fun w : Torus d L => torusDist z w = 1) =
      (neighbors z).val := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hNb z).2 w).symm
  unfold act
  calc ∑ y : Torus d L, torusK d L (x+z) y * u σ 0 1 y
      = ∑ w : Torus d L, torusK d L (x+z) (x+w) * u σ 0 1 (x+w) :=
        (Equiv.sum_comp (Equiv.addLeft x)
          (fun y => torusK d L (x+z) y * u σ 0 1 y)).symm
    _ = ∑ w ∈ Finset.univ.filter (fun w : Torus d L => torusDist z w = 1),
          (2 * (d.val : ℝ))⁻¹ * u σ 0 1 (x+w) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [torusK, hT, ite_mul, zero_mul]
    _ = (2 * (d.val : ℝ))⁻¹ * ∑ w ∈ (neighbors z).val, u σ 0 1 (x+w) := by
        rw [hFilt, Finset.mul_sum]

public theorem gcNeighborAct : Parisi.gcNeighborActStatement := by
  unfold Parisi.gcNeighborActStatement
  intro hG d L σ x z
  exact gc_neighbor_act_of_geometry hG d L σ x z

end Parisi.GrowingComparison.Proofs
