module
public import Parisi.MomentBound.Statements.Rows

namespace Parisi.MomentBound.Proofs

open Parisi Parisi.Contracts

private theorem mbK_tdist_self {d : Dim} {L : Side} (x : Torus d L) :
    torusDist x x = 0 := by
  unfold torusDist
  simp

private theorem mbK_tdist_comm {d : Dim} {L : Side} (x y : Torus d L) :
    torusDist x y = torusDist y x := by
  unfold torusDist
  exact Finset.sum_congr rfl fun i _ => min_comm _ _

private theorem mbK_diag {d : Dim} {L : Side} (x : Torus d L) :
    torusK d L x x = 0 := by
  simp [torusK, mbK_tdist_self]

private theorem mbK_symm {d : Dim} {L : Side} (x y : Torus d L) :
    torusK d L x y = torusK d L y x := by
  simp only [torusK, mbK_tdist_comm x y]

private theorem mbK_trans {d : Dim} {L : Side} (hG : GeometryStatement)
    (x y z : Torus d L) :
    torusK d L (x + z) (y + z) = torusK d L x y := by
  simp only [torusK, ((hG d).2.2 L).2.2.2.2.1 x y z]

private theorem mbK_row {d : Dim} {L : Side} (hG : GeometryStatement)
    (x : Torus d L) :
    (∑ z, torusK d L x z) = 1 := by
  have hn := ((hG d).2.2 L).2.2.2.1 x
  have hset : (Finset.univ.filter fun z : Torus d L => torusDist x z = 1) =
      (neighbors x).val := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hn.2 z).symm
  have hdeg : (Finset.univ.filter fun z : Torus d L => torusDist x z = 1).card =
      2 * d.val := by
    rw [hset, hn.1]
  have hpos : (0 : ℝ) < (d.val : ℝ) := by exact_mod_cast d.pos
  simp only [torusK]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hdeg, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (mul_pos two_pos hpos).ne'

public theorem MbKernelRows : Parisi.MbKernelRowsStatement := by
  unfold Parisi.MbKernelRowsStatement Parisi.mbKernelRows
  intro hG d L
  exact ⟨fun x => ⟨mbK_diag x, mbK_row hG x⟩, fun x y => mbK_symm x y,
    fun x y z => mbK_trans hG x y z⟩

end Parisi.MomentBound.Proofs
