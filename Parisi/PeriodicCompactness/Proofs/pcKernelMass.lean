module
public import Parisi.PeriodicCompactness.Statements.Kernels

namespace Parisi.PeriodicCompactness.Proofs

open Parisi Parisi.Contracts

private theorem torusK_row_nonneg (d : Dim) (L : Side) (z : Torus d L) :
    0 ≤ torusK d L 0 z := by
  simp only [torusK]
  split_ifs <;> positivity

private theorem torusK_row_zero (d : Dim) (L : Side)
    (hz : ∀ x y : Torus d L, torusDist x y = 0 ↔ x = y) :
    torusK d L 0 0 = 0 := by
  have h00 : torusDist (0 : Torus d L) 0 = 0 := (hz 0 0).2 rfl
  simp [torusK, h00]

private theorem torusK_row_neg (d : Dim) (L : Side)
    (hsym : ∀ x y : Torus d L, torusDist x y = torusDist y x)
    (hTr : ∀ x y z : Torus d L, torusDist (x + z) (y + z) = torusDist x y)
    (z : Torus d L) :
    torusK d L 0 (-z) = torusK d L 0 z := by
  have key : torusDist (0 : Torus d L) (-z) = torusDist 0 z := by
    rw [← hTr 0 (-z) z, zero_add, neg_add_cancel]
    exact hsym z 0
  simp only [torusK, key]

private theorem torusK_row_sum (d : Dim) (L : Side)
    (hNb : ∀ x : Torus d L, (neighbors x).val.card = 2 * d.val ∧
      ∀ y, y ∈ (neighbors x).val ↔ torusDist x y = 1) :
    ∑ z : Torus d L, torusK d L 0 z = 1 := by
  have hset : Finset.univ.filter (fun z : Torus d L => torusDist 0 z = 1) =
      (neighbors (0 : Torus d L)).val := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hNb 0).2 z).symm
  have hd : (d.val : ℝ) ≠ 0 := by exact_mod_cast d.pos.ne'
  have h2 : (2 * (d.val : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hd
  simp only [torusK]
  rw [← Finset.sum_filter, Finset.sum_const, hset, (hNb 0).1, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ h2

public theorem pcKernelMass : Parisi.pcKernelMassStatement := by
  unfold Parisi.pcKernelMassStatement
  intro hGeom d L
  unfold Parisi.Contracts.GeometryStatement at hGeom
  obtain ⟨hGD, -, -, hNb, hTr, -, -, -⟩ := (hGeom d).2.2 L
  obtain ⟨hz, hsym, -, -⟩ := hGD
  unfold SpinGlass.IsKernel
  refine ⟨torusK_row_nonneg d L, torusK_row_zero d L hz, torusK_row_neg d L hsym hTr, ?_, ?_⟩
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    exact torusK_row_sum d L hNb

end Parisi.PeriodicCompactness.Proofs
