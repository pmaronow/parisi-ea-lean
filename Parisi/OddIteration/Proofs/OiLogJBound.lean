module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi Spatial

private theorem oiH_pos_aux (C : ℝ) (m n v b : ℕ) (hC : 0 < C) (hm : 4 ≤ m) :
    0 < oiH C m n v b := by
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hv : (0:ℝ) ≤ (v:ℝ) := Nat.cast_nonneg v
  have hb : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b
  have hm4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hm3 : (0:ℝ) < (m:ℝ)^3 := pow_pos (by linarith) 3
  have hX : (0:ℝ) < oiX C m n v b := by
    unfold oiX
    apply mul_pos
    · linarith
    · linarith
  unfold oiH
  exact mul_pos (by norm_num) (pow_pos hX _)

private theorem oiLogJ_split_aux (C : ℝ) (m n v R : ℕ) (hHpos : 0 < oiH C m n v 0) :
    Real.log (oiJ C m n v R) =
      Real.log (oiH C m n v 0) + (m:ℝ) * Real.log (1 + 3*((growRadius 60 m R : ℕ) : ℝ)) := by
  have hg : (0:ℝ) ≤ ((growRadius 60 m R : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpos3 : (0:ℝ) < 1 + 3*((growRadius 60 m R : ℕ) : ℝ) := by linarith
  unfold oiJ
  rw [Real.log_mul hHpos.ne' (pow_pos hpos3 _).ne', Real.log_pow]

public theorem OiLogJBound : Parisi.oiLogJBoundStatement := by
  unfold Parisi.oiLogJBoundStatement Parisi.oiLogHStatement Parisi.oiLogRadiusStatement
    Parisi.oiLogJStatement
  intro hH hR C m n v R hC hm hn hv
  have hHpos : 0 < oiH C m n v 0 := oiH_pos_aux C m n v 0 hC hm
  have hHlog := hH C m n v 0 hC hm hn hv
  simp only [Nat.cast_zero, add_zero] at hHlog
  have h2 : Real.log (oiH C m n v 0) ≤ Real.log (2 * oiH C m n v 0) :=
    Real.log_le_log hHpos (by linarith)
  have hRad := hR m R
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have hmul := mul_le_mul_of_nonneg_left hRad hm0
  rw [oiLogJ_split_aux C m n v R hHpos]
  linarith

end Parisi.OddIteration.Proofs
