module
public import Parisi.OddIteration.Statements.Cost

namespace Parisi.OddIteration.Proofs

open Parisi

private theorem oiLogArg_nonneg (n v b : ℕ) (hn : 1 ≤ n) :
    (0:ℝ) ≤ Real.log ((n:ℝ)+v+b) := by
  apply Real.log_nonneg
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0:ℝ) ≤ v := by positivity
  have h3 : (0:ℝ) ≤ b := by positivity
  linarith

private theorem oiX_pos (C : ℝ) (m n v b : ℕ) (hC : 0 < C) (hn : 1 ≤ n) :
    0 < oiX C m n v b := by
  unfold oiX
  have h1 : (0:ℝ) < C + 1 := by linarith
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (0:ℝ) ≤ v := by positivity
  have h4 : (0:ℝ) ≤ b := by positivity
  have h5 : (0:ℝ) ≤ 100 * (m:ℝ)^3 := by positivity
  apply mul_pos h1
  linarith

private theorem log_sixteen_le : Real.log 16 ≤ 15 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  linarith

private theorem oiLogH_of_logX (hX : oiLogXStatement) : oiLogHStatement := by
  intro C m n v b hC hm hn hv
  have hXpos : 0 < oiX C m n v b := oiX_pos C m n v b hC hn
  have hlogX := hX C m n v b hC hm hn hv
  have hL : (0:ℝ) ≤ Real.log ((n:ℝ)+v+b) := oiLogArg_nonneg n v b hn
  have hH : 2 * oiH C m n v b = 16 * oiX C m n v b ^ (4*m+2) := by
    unfold oiH
    ring
  rw [hH, Real.log_mul (by norm_num) (pow_ne_zero _ hXpos.ne'), Real.log_pow]
  push_cast
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hC110 : (110:ℝ) ≤ C + 110 := by linarith

  have hU0 : 0 ≤ (C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b)) := by
    apply mul_nonneg <;> linarith
  have hmL : (4:ℝ) ≤ (m:ℝ)+Real.log ((n:ℝ)+v+b) := by linarith
  have hUge : (110:ℝ)*4 ≤ (C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b)) :=
    mul_le_mul hC110 hmL (by norm_num) (by linarith)
  have hmU : (4:ℝ)*(110*4) ≤ (m:ℝ)*((C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b))) :=
    mul_le_mul hm4 hUge (by norm_num) (by linarith)

  have h1 : (4*(m:ℝ)+2) * Real.log (oiX C m n v b)
      ≤ (4*(m:ℝ)+2) * ((C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b))) :=
    mul_le_mul_of_nonneg_left hlogX (by linarith)

  have h2 : (4*(m:ℝ)+2) * ((C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b)))
      ≤ 5 * (m:ℝ) * ((C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b))) := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ) - 2 by linarith) hU0]

  have h3 : Real.log 16 ≤ (m:ℝ)*((C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b))) := by
    linarith [log_sixteen_le]

  have hrhs : 6*(C+110)*(m:ℝ)*((m:ℝ)+Real.log ((n:ℝ)+v+b))
      = 6 * ((m:ℝ)*((C+110)*((m:ℝ)+Real.log ((n:ℝ)+v+b)))) := by
    ring
  linarith [h1, h2, h3, hrhs]

public theorem OiLogHBound : Parisi.oiLogHBoundStatement := by
  unfold Parisi.oiLogHBoundStatement
  exact fun hX => oiLogH_of_logX hX

end Parisi.OddIteration.Proofs
