module
public import Parisi.TaylorExpansion.Statements.Correction

namespace Parisi.TaylorExpansion.Proofs

open Parisi.Spatial

private lemma tayC_wordCost_eight (C : ℝ) (n m : ℕ) :
    wordCost (8*C) n m = (8:ℝ)^(4*m) * wordCost C n m := by
  unfold wordCost
  have h : 8*C*((n+m : ℕ):ℝ) = 8*(C*((n+m : ℕ):ℝ)) := by ring
  rw [h, mul_pow]

private lemma tayC_wordCost_ge_one (C : ℝ) (n m : ℕ) (hn : 1 ≤ n) (hC : 1 ≤ C) :
    1 ≤ wordCost C n m := by
  unfold wordCost
  have hnm : (1:ℝ) ≤ ((n+m : ℕ):ℝ) := by
    exact_mod_cast (by omega : 1 ≤ n+m)
  have h1 : (1:ℝ) ≤ C * ((n+m : ℕ):ℝ) := one_le_mul_of_one_le_of_one_le hC hnm
  exact one_le_pow₀ h1

private lemma tayC_eight_pow (m : ℕ) :
    (8:ℝ)^(4*m) = (2:ℝ)^(4*m) * (4:ℝ)^(4*m) := by
  rw [← mul_pow]
  norm_num

private lemma tayC_six_le_four_pow (m : ℕ) (hm : 4 ≤ m) :
    (6:ℝ) ≤ (4:ℝ)^(4*m) := by
  have h : (4:ℝ)^2 ≤ (4:ℝ)^(4*m) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at h
  linarith

public theorem TayCCost : Parisi.TayCCostStatement := by
  unfold Parisi.TayCCostStatement
  intro m n j k q C hm hn hj hk hC
  have hW : 1 ≤ wordCost C n m := tayC_wordCost_ge_one C n m hn hC
  have hW0 : 0 ≤ wordCost C n m := by linarith
  have hk' : (k:ℝ) ≤ 2 * (q:ℝ) := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hq0 : (0:ℝ) ≤ (q:ℝ) := Nat.cast_nonneg q
  have hj2 : (2:ℝ)^j ≤ (2:ℝ)^(4*m) := pow_le_pow_right₀ (by norm_num) hj.le
  have hpos2 : (0:ℝ) ≤ (2:ℝ)^j := by positivity
  have h2W : 2 + wordCost C n m ≤ 3 * wordCost C n m := by linarith
  have hX0 : (0:ℝ) ≤ 2 + wordCost C n m := by linarith
  have hXY : (2:ℝ)^j * (2 + wordCost C n m) ≤ (2:ℝ)^(4*m) * (3 * wordCost C n m) :=
    mul_le_mul hj2 h2W hX0 (by positivity)
  have h6 : (6:ℝ) ≤ (4:ℝ)^(4*m) := tayC_six_le_four_pow m hm
  rw [tayC_wordCost_eight, tayC_eight_pow]
  calc (k:ℝ) * ((2:ℝ)^j * (2 + wordCost C n m))
      ≤ (2 * (q:ℝ)) * ((2:ℝ)^(4*m) * (3 * wordCost C n m)) :=
        mul_le_mul hk' hXY (mul_nonneg hpos2 hX0) (by positivity)
    _ = ((q:ℝ) * ((2:ℝ)^(4*m) * wordCost C n m)) * 6 := by ring
    _ ≤ ((q:ℝ) * ((2:ℝ)^(4*m) * wordCost C n m)) * (4:ℝ)^(4*m) :=
        mul_le_mul_of_nonneg_left h6
          (mul_nonneg hq0 (mul_nonneg (by positivity) hW0))
    _ = (q:ℝ) * (((2:ℝ)^(4*m) * (4:ℝ)^(4*m)) * wordCost C n m) := by ring

end Parisi.TaylorExpansion.Proofs
