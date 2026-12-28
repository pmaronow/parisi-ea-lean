module
public import Parisi.TorusProfile.Statements.Rows

namespace Parisi.TorusProfile.Proofs

open Finset

private theorem torusK_eq_ite_neighbors {d : Dim} {L : Side} (hN : TPNeighbors d L)
    (x y : Torus d L) :
    torusK d L x y = if y ∈ (neighbors x).val then (2 * (d.val : ℝ))⁻¹ else 0 := by
  by_cases h : y ∈ (neighbors x).val
  · have hd : torusDist x y = 1 := (hN x y).1 h
    simp [torusK, h, hd]
  · have hne : ¬ torusDist x y = 1 := fun h' => h ((hN x y).2 h')
    simp [torusK, h, hne]

private theorem sum_torusK_mul_eq {d : Dim} {L : Side} (hN : TPNeighbors d L)
    (x : Torus d L) (f : Torus d L → ℝ) :
    (∑ y, torusK d L x y * f y) = (2 * (d.val : ℝ))⁻¹ * ∑ y ∈ (neighbors x).val, f y := by
  have h1 : ∀ y, torusK d L x y * f y =
      (2 * (d.val : ℝ))⁻¹ * (if y ∈ (neighbors x).val then f y else 0) := by
    intro y
    rw [torusK_eq_ite_neighbors hN x y]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.mul_sum, Finset.sum_ite_mem_eq]

public theorem tpRowAction : Parisi.tpRowActionStatement := by
  unfold Parisi.tpRowActionStatement
  intro d L hN x
  unfold TPRowAction
  intro f
  rw [sum_torusK_mul_eq hN x f]
  ring

end Parisi.TorusProfile.Proofs
