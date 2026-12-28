module
public import Parisi.SpectralMoments.Statements.Rows

namespace Parisi.SpectralMoments.Proofs

open Parisi Parisi.Spatial

private lemma smss_sq_sub_le (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma smss_sum_sq_shift {d : Dim} {L : Side} (s : Torus d L) (w : Vec d L) :
    ∑ z, w (z - s) ^ 2 = ∑ z, w z ^ 2 :=
  Equiv.sum_comp (Equiv.subRight s) (fun y => w y ^ 2)

private lemma smss_sizeSq_diff_le {d : Dim} {L : Side} (s : Torus d L) (v : Vec d L) :
    sizeSq (fun z => v z - v (z - s)) ≤ 4 * sizeSq v := by
  have hpt : sizeSq (fun z => v z - v (z - s)) ≤ ∑ z, (2 * v z ^ 2 + 2 * v (z - s) ^ 2) := by
    unfold sizeSq
    exact Finset.sum_le_sum (fun z _ => smss_sq_sub_le (v z) (v (z - s)))
  have hsum : ∑ z, (2 * v z ^ 2 + 2 * v (z - s) ^ 2) = 4 * sizeSq v := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, smss_sum_sq_shift s v]
    unfold sizeSq
    ring
  linarith

public theorem SmShiftSquares : Parisi.SmShiftSquaresStatement := by
  unfold Parisi.SmShiftSquaresStatement
  intro d L v s
  exact smss_sizeSq_diff_le s v

end Parisi.SpectralMoments.Proofs
