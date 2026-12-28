module
public import Parisi.OddIteration.Statements.Cost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

namespace Parisi.OddIteration.Proofs

private lemma oi_key (a L P K : ℝ) (ha : 4 ≤ a) (hL : 0 ≤ L) (hP : 0 ≤ P) (hK : 110 ≤ K) :
    60*K*(a^4 + a^3*L) + (6*K*a^2 + 6*K*a*L + 13*a + 60*a^3 + a*P) ≤
      100*K*(a^4 + a^3*L + a*P) := by
  have ha0 : 0 ≤ a := by linarith
  have hK0 : 0 ≤ K := by linarith
  have h2 : (16:ℝ) ≤ a^2 := by nlinarith
  have h16a2 : 16 * a^2 ≤ a^4 := by nlinarith [sq_nonneg a]
  have h16a3 : 16 * a ≤ a^3 := by nlinarith [sq_nonneg a]
  have h4a3 : 4 * a^3 ≤ a^4 := by nlinarith [pow_nonneg ha0 3]
  have ha3 : a ≤ a^3 := by linarith
  have ha4_0 : 0 ≤ a^4 := pow_nonneg ha0 4
  have hKa4 : 110 * a^4 ≤ K * a^4 := mul_le_mul_of_nonneg_right hK ha4_0
  have hKa2 : K * (16 * a^2) ≤ K * a^4 := mul_le_mul_of_nonneg_left h16a2 hK0
  have hL3 : 16 * a * L ≤ a^3 * L := mul_le_mul_of_nonneg_right h16a3 hL
  have hKL : K * (16 * a * L) ≤ K * (a^3 * L) := mul_le_mul_of_nonneg_left hL3 hK0
  have hP0 : 0 ≤ a * P := mul_nonneg ha0 hP
  have hKP : a * P ≤ K * (a * P) := by nlinarith
  have hnonL : 0 ≤ K * a^3 * L := mul_nonneg (mul_nonneg hK0 (pow_nonneg ha0 3)) hL
  linarith

public theorem OiXiBound : Parisi.oiXiBoundStatement := by
  unfold Parisi.oiXiBoundStatement
  intro hG hJ
  unfold Parisi.oiFreeCostStatement
  intro C m n v R hC hm hn hv
  unfold Parisi.oiFreeExp
  have hG' := hG C m n v 0 hC hm hn hv
  have hJ' := hJ C m n v R hC hm hn hv
  simp only [Nat.cast_zero, add_zero] at hG'
  have hC1 : 0 < C + 1 := by linarith
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hnv : 0 < (n:ℝ) + v := by linarith
  have hR0 : (0:ℝ) ≤ R := by positivity
  have hm3 : (0:ℝ) ≤ (m:ℝ)^3 := pow_nonneg (by linarith) 3
  have hX : 0 < Parisi.oiX C m n v 0 := by
    unfold Parisi.oiX
    have h0 : ((0:ℕ):ℝ) = 0 := Nat.cast_zero
    apply mul_pos hC1
    linarith
  have hH : 0 < Parisi.oiH C m n v 0 := by
    unfold Parisi.oiH
    exact mul_pos (by norm_num) (pow_pos hX _)
  have hG0 : 0 < Parisi.oiG C m n v 0 := by
    unfold Parisi.oiG
    exact pow_pos (mul_pos (by norm_num) hH) _
  have hJ0 : 0 < Parisi.oiJ C m n v R := by
    unfold Parisi.oiJ
    exact mul_pos hH (pow_pos (by positivity) _)
  have hXi : 0 < Parisi.Spatial.Xi m n v R := by
    unfold Parisi.Spatial.Xi
    exact mul_pos (mul_pos (Real.exp_pos _) (pow_pos hnv _)) (pow_pos (by positivity) _)
  have hnv_ne : (n:ℝ) + v ≠ 0 := hnv.ne'
  have hR1 : (1:ℝ) + R ≠ 0 := by positivity
  have hLX : Real.log (Parisi.Spatial.Xi m n v R) =
      (m:ℝ)^4 + (m:ℝ)^3 * Real.log ((n:ℝ) + v) + (m:ℝ) * Real.log (1 + (R:ℝ)) := by
    unfold Parisi.Spatial.Xi
    rw [Real.log_mul (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ hnv_ne))
          (pow_ne_zero _ hR1),
        Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ hnv_ne),
        Real.log_exp, Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hL0 : 0 ≤ Real.log ((n:ℝ) + v) := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ Real.log (1 + (R:ℝ)) := Real.log_nonneg (by linarith)
  have hKey := oi_key (m:ℝ) (Real.log ((n:ℝ) + v)) (Real.log (1 + (R:ℝ))) (C + 110)
    hm' hL0 hP0 (by linarith)
  have hlogGJ : Real.log (Parisi.oiG C m n v 0 * Parisi.oiJ C m n v R) =
      Real.log (Parisi.oiG C m n v 0) + Real.log (Parisi.oiJ C m n v R) :=
    Real.log_mul hG0.ne' hJ0.ne'
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hXi]
  rw [← Real.exp_log (mul_pos hG0 hJ0)]
  refine Real.exp_le_exp.mpr ?_
  rw [hlogGJ, hLX]
  linarith [hG', hJ', hKey]

end Parisi.OddIteration.Proofs
