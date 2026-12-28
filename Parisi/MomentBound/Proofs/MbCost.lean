module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma exp_one_ge_two : (2:ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1:ℝ)
  linarith

private lemma eight_le_exp_three : (8:ℝ) ≤ Real.exp 3 := by
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  have h := exp_one_ge_two
  calc (8:ℝ) = 2 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h 3

private lemma sixteen_le_exp_four : (16:ℝ) ≤ Real.exp 4 := by
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h4]
  have h := exp_one_ge_two
  calc (16:ℝ) = 2 ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h 4

private lemma pow_le_exp_three (c : ℝ) (hc : 0 ≤ c) (h : c ≤ Real.exp 3) (m : ℕ) :
    c ^ m ≤ Real.exp ((m:ℝ) * 3) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hc h m

public theorem MbCost : Parisi.MbCostStatement := by
  intro K m hK hm
  unfold Parisi.mbH Parisi.mbA Parisi.mbCost
  have hK0 : (0:ℝ) < K := by linarith
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : m ≠ 0 := by omega
  have hmK : (m:ℝ) ≤ (m:ℝ) ^ 4 := le_self_pow₀ hm1 (by norm_num)
  have hm5 : (m:ℝ) ≤ (m:ℝ) ^ 5 := le_self_pow₀ hm1 (by norm_num)
  have hpow4 : (0:ℝ) ≤ (m:ℝ) ^ 4 := by positivity

  have hlin : (m:ℝ) * 3 ≤ K * (m:ℝ) ^ 4 := by
    have h1 : 3 * (m:ℝ) ^ 4 ≤ K * (m:ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) hpow4
    nlinarith
  have hA1 : (1:ℝ) ≤ Real.exp (K * (m:ℝ) ^ 4) :=
    Real.one_le_exp (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    exact one_le_pow₀ (by norm_num)
  ·
    have h4 : (4:ℝ) ≤ Real.exp 3 := by linarith [eight_le_exp_three]
    exact (pow_le_exp_three 4 (by norm_num) h4 m).trans
      (Real.exp_le_exp.mpr hlin)
  ·
    have h8 : (1:ℝ) ≤ 8 * Real.exp (K * (m:ℝ) ^ 4) := by linarith
    have hle : 8 * Real.exp (K * (m:ℝ) ^ 4) ≤ (8 * Real.exp (K * (m:ℝ) ^ 4)) ^ m :=
      le_self_pow₀ h8 hm0
    have hnonneg : (0:ℝ) ≤ Real.exp (K * (m:ℝ) ^ 4) := (Real.exp_pos _).le
    linarith
  ·
    have key : (8 * Real.exp (K * (m:ℝ) ^ 4)) ^ m
        = 8 ^ m * Real.exp ((m:ℝ) * (K * (m:ℝ) ^ 4)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
    rw [key]
    have hexp : Real.exp ((K + 10) * (m:ℝ) ^ 5)
        = Real.exp (10 * (m:ℝ) ^ 5) * Real.exp ((m:ℝ) * (K * (m:ℝ) ^ 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]

    have h8m : (8:ℝ) ^ m ≤ Real.exp ((m:ℝ) * 3) :=
      pow_le_exp_three 8 (by norm_num) eight_le_exp_three m
    have h16 : 16 * (8:ℝ) ^ m ≤ Real.exp 4 * Real.exp ((m:ℝ) * 3) :=
      mul_le_mul sixteen_le_exp_four h8m (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add] at h16
    have hsum : 4 + (m:ℝ) * 3 ≤ 10 * (m:ℝ) ^ 5 := by linarith
    have h16' : 16 * (8:ℝ) ^ m ≤ Real.exp (10 * (m:ℝ) ^ 5) :=
      h16.trans (Real.exp_le_exp.mpr hsum)
    have hX : (0:ℝ) < Real.exp ((m:ℝ) * (K * (m:ℝ) ^ 4)) := Real.exp_pos _
    calc 16 * (8 ^ m * Real.exp ((m:ℝ) * (K * (m:ℝ) ^ 4)))
        = (16 * 8 ^ m) * Real.exp ((m:ℝ) * (K * (m:ℝ) ^ 4)) := by ring
      _ ≤ Real.exp (10 * (m:ℝ) ^ 5) * Real.exp ((m:ℝ) * (K * (m:ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right h16' hX.le

end Parisi.MomentBound.Proofs
