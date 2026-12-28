module
public import Parisi.AuxLevel.Statements.Spatial

namespace Parisi.AuxLevel.Proofs

open Parisi Parisi.Spatial

private lemma sq_sub_le_two_sq_add (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sum_sq_shift {d : Dim} {L : Side} (s : Torus d L) (w : Vec d L) :
    ∑ x, w (x + s) ^ 2 = ∑ x, w x ^ 2 :=
  Equiv.sum_comp (Equiv.addRight s) (fun y => w y ^ 2)

private lemma sizeSq_diff_le_four {d : Dim} {L : Side} (s : Torus d L) (w : Vec d L) :
    sizeSq (diff s w) ≤ 4 * sizeSq w := by
  have hpt : sizeSq (diff s w) ≤ ∑ x, (2 * w x ^ 2 + 2 * w (x + s) ^ 2) := by
    unfold sizeSq
    exact Finset.sum_le_sum (fun x _ => sq_sub_le_two_sq_add (w x) (w (x + s)))
  have hsum : ∑ x, (2 * w x ^ 2 + 2 * w (x + s) ^ 2) = 4 * sizeSq w := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_sq_shift s w]
    unfold sizeSq
    ring
  linarith

public theorem ALDiffBound : Parisi.ALDiffBoundStatement := by
  unfold Parisi.ALDiffBoundStatement
  intro d L hK s v
  have h := hK.2 v
  rw [one_pow, one_mul] at h
  have h4 := sizeSq_diff_le_four s (act (torusK d L) v)
  linarith

end Parisi.AuxLevel.Proofs
