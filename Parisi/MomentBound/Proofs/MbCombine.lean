module
public import Parisi.MomentBound.Statements.Transfer

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma floor_nonneg_mb (d : Dim) (m : ℕ) : 0 ≤ Parisi.mbFloor d m := by
  unfold Parisi.mbFloor
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma cost_ge_one_mb (J : ℝ) (m : ℕ) (hJ : 0 ≤ J) : 1 ≤ Parisi.mbCost J m := by
  unfold Parisi.mbCost
  exact Real.one_le_exp (mul_nonneg hJ (by positivity))

private lemma pin_ge_one_mb (C : ℝ) (hC : 0 < C) : 1 ≤ Parisi.mbP C := by
  unfold Parisi.mbP
  exact Real.one_le_exp (by linarith)

private lemma cost_mono_mb (J J' : ℝ) (m : ℕ) (h : J ≤ J') :
    Parisi.mbCost J m ≤ Parisi.mbCost J' m := by
  unfold Parisi.mbCost
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

private lemma two_P_sq_H_le_mb (J C : ℝ) (m : ℕ) (hC : 0 < C) (hm : 4 ≤ m) :
    2 * Parisi.mbP C ^ 2 * Parisi.mbCost J m ≤ Parisi.mbCost (J+36*C+1) m := by
  have hm1 : (1:ℕ) ≤ m := by omega
  have hk : (1:ℝ) ≤ (m:ℝ)^5 := one_le_pow₀ (by exact_mod_cast hm1)
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h2 : (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  have hPsq : Parisi.mbP C ^ 2 = Real.exp (36*C) := by
    unfold Parisi.mbP
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hlhs : 2 * Parisi.mbP C ^ 2 * Parisi.mbCost J m
      = Real.exp (Real.log 2 + 36*C + J * (m:ℝ)^5) := by
    rw [hPsq]
    unfold Parisi.mbCost
    rw [Real.exp_add, Real.exp_add, ← h2]
  have hrhs : Parisi.mbCost (J+36*C+1) m = Real.exp ((J+36*C+1) * (m:ℝ)^5) := rfl
  rw [hlhs, hrhs]
  apply Real.exp_le_exp.mpr
  have hCk : 0 ≤ C * ((m:ℝ)^5 - 1) := mul_nonneg hC.le (by linarith)
  nlinarith

private lemma orig_case_mb (J C : ℝ) (d : Dim) (m : ℕ) (Maux Morig : ℝ)
    (hJ : 0 ≤ J) (hC : 0 < C) (hm : 4 ≤ m)
    (hA : Maux ≤ Parisi.mbCost J m * Parisi.mbFloor d m)
    (hO : Morig ≤ Parisi.mbP C * (Parisi.mbP C * Maux + Parisi.mbFloor d m)) :
    Morig ≤ Parisi.mbCost (J+36*C+1) m * Parisi.mbFloor d m := by
  have ht : 0 ≤ Parisi.mbFloor d m := floor_nonneg_mb d m
  have hH1 : 1 ≤ Parisi.mbCost J m := cost_ge_one_mb J m hJ
  have hP1 : 1 ≤ Parisi.mbP C := pin_ge_one_mb C hC
  have hPnn : 0 ≤ Parisi.mbP C := by linarith
  have hPH : 1 ≤ Parisi.mbP C * Parisi.mbCost J m := by nlinarith

  have h1 : Parisi.mbP C * Maux ≤ Parisi.mbP C * (Parisi.mbCost J m * Parisi.mbFloor d m) :=
    mul_le_mul_of_nonneg_left hA hPnn

  have hPt : 0 ≤ Parisi.mbP C * Parisi.mbFloor d m * (Parisi.mbP C * Parisi.mbCost J m - 1) :=
    mul_nonneg (mul_nonneg hPnn ht) (by linarith)
  have h2 : Parisi.mbP C * Parisi.mbFloor d m
      ≤ Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m := by
    nlinarith [hPt]
  have h3 : Parisi.mbP C * (Parisi.mbP C * Maux + Parisi.mbFloor d m)
      ≤ Parisi.mbP C * (Parisi.mbP C * (Parisi.mbCost J m * Parisi.mbFloor d m)
          + Parisi.mbFloor d m) := by
    apply mul_le_mul_of_nonneg_left _ hPnn
    have := mul_le_mul_of_nonneg_left hA hPnn
    linarith
  have hsq : Parisi.mbP C * (Parisi.mbP C * (Parisi.mbCost J m * Parisi.mbFloor d m)
          + Parisi.mbFloor d m)
      = Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m
        + Parisi.mbP C * Parisi.mbFloor d m := by ring
  have hcomb : Morig ≤ 2 * Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m := by
    have h4 : 2 * Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m
        = Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m
          + Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m := by ring
    rw [h4]
    linarith
  have hE := two_P_sq_H_le_mb J C m hC hm
  have hfin := mul_le_mul_of_nonneg_right hE ht
  calc Morig ≤ 2 * Parisi.mbP C ^ 2 * Parisi.mbCost J m * Parisi.mbFloor d m := hcomb
    _ = (2 * Parisi.mbP C ^ 2 * Parisi.mbCost J m) * Parisi.mbFloor d m := by ring
    _ ≤ Parisi.mbCost (J+36*C+1) m * Parisi.mbFloor d m := hfin

private lemma aux_case_mb (J C : ℝ) (d : Dim) (m : ℕ) (Maux : ℝ)
    (hC : 0 < C) (hA : Maux ≤ Parisi.mbCost J m * Parisi.mbFloor d m) :
    Maux ≤ Parisi.mbCost (J+36*C+1) m * Parisi.mbFloor d m := by
  have hH : Parisi.mbCost J m ≤ Parisi.mbCost (J+36*C+1) m := cost_mono_mb _ _ m (by linarith)
  have ht : 0 ≤ Parisi.mbFloor d m := floor_nonneg_mb d m
  exact le_trans hA (mul_le_mul_of_nonneg_right hH ht)

public theorem MbCombine : Parisi.MbCombineStatement := by
  intro J C d m M hJ hC hm hA hO i
  cases i with
  | original => exact orig_case_mb J C d m (M .auxiliary) (M .original) hJ hC hm hA hO
  | auxiliary => exact aux_case_mb J C d m (M .auxiliary) hC hA

end Parisi.MomentBound.Proofs
