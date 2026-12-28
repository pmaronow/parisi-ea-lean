module
public import Parisi.StarGeometry.Statements.Moments

namespace Parisi.StarGeometry.Proofs

open Parisi Parisi.Contracts

private theorem torusK_row_sum (hG : GeometryStatement) (d : Dim) (L : Side)
    (x : Torus d L) : (∑ z, torusK d L x z) = 1 := by
  obtain ⟨_, _, _, hnb, _⟩ := (hG d).2.2 L
  obtain ⟨hcard, hmem⟩ := hnb x
  have hfilt : Finset.univ.filter (fun z => torusDist x z = 1) = (neighbors x).val := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmem y).symm
  have hpos : (0 : ℝ) < (d.val : ℝ) := by
    exact_mod_cast d.property
  have hne : (2 * (d.val : ℝ)) ≠ 0 := by
    positivity
  have hsum : (∑ z, torusK d L x z) =
      ∑ z ∈ Finset.univ.filter (fun z => torusDist x z = 1), (2 * (d.val : ℝ))⁻¹ := by
    simp only [Finset.sum_filter, torusK]
  rw [hsum, hfilt, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hne

public theorem sgKSum : Parisi.sgKSumStatement := by
  unfold Parisi.sgKSumStatement
  intro hG d L x
  exact torusK_row_sum hG d L x

end Parisi.StarGeometry.Proofs
