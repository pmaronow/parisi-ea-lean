module
public import Parisi.MomentBound.Statements.Transfer

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma four_le_exp_two : (4:ℝ) ≤ Real.exp 2 := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

private lemma four_pow_succ_le_exp (m : ℕ) :
    (4:ℝ)^(m+1) ≤ Real.exp (2 * ((m:ℝ)+1)) := by
  have h : Real.exp (2 * ((m:ℝ)+1)) = Real.exp 2 ^ (m+1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]
  exact pow_le_pow_left₀ (by norm_num) four_le_exp_two _

private lemma budget_le (m : ℕ) (hm : 4 ≤ m) :
    2 * ((m:ℝ)+1) ≤ 4 * (m:ℝ)^5 := by
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ (by linarith)
  have h5 : (m:ℝ) ≤ (m:ℝ)^5 := by
    have : (m:ℝ)^5 = (m:ℝ) * (m:ℝ)^4 := by ring
    rw [this]
    nlinarith
  linarith

private lemma coeff_le (I : ℝ) (m : ℕ) (hm : 4 ≤ m) :
    (4:ℝ)^(m+1) * mbCost I m ≤ mbCost (I+4) m := by
  have hc : 0 ≤ mbCost I m := (Real.exp_pos _).le
  have hexp : mbCost (I+4) m = mbCost I m * Real.exp (4 * (m:ℝ)^5) := by
    unfold mbCost
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, mul_comm (mbCost I m)]
  exact mul_le_mul_of_nonneg_right
    ((four_pow_succ_le_exp m).trans (Real.exp_le_exp.mpr (budget_le m hm))) hc

private lemma pow_four_succ (m : ℕ) : (4:ℝ)^(m+1) = 2^(2*m) * 4 := by
  rw [pow_succ, pow_mul]
  norm_num

private lemma floor_nonneg (d : Dim) (m : ℕ) : 0 ≤ mbFloor d m :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

public theorem MbPath : Parisi.MbPathStatement := by
  intro I d m r h X hm hh hX
  have hF0 : 0 ≤ mbFloor d m := floor_nonneg d m
  have hR0 : (0:ℝ) ≤ (1 + (r:ℝ))^(2*m) := pow_nonneg (by positivity) _
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X

  have hXsq : X ≤ (Real.sqrt X)^2 := by
    rcases le_or_gt 0 X with h0 | h0
    · exact (Real.sq_sqrt h0).ge
    · linarith [sq_nonneg (Real.sqrt X)]

  have hsq : (Real.sqrt X)^2 ≤ ((2 * (1 + (r:ℝ)))^m * h)^2 :=
    pow_le_pow_left₀ hs0 hX 2
  have hsplit : (2 * (1 + (r:ℝ)))^m = (2:ℝ)^m * (1 + (r:ℝ))^m := mul_pow _ _ _
  have hexpand : ((2 * (1 + (r:ℝ)))^m * h)^2
      = (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) * h^2 := by
    rw [hsplit]
    ring
  have hpow_nonneg : (0:ℝ) ≤ (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) :=
    mul_nonneg (pow_nonneg (by norm_num) _) hR0

  have hstep : (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) * h^2
      ≤ (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) * (4 * mbCost I m * mbFloor d m) :=
    mul_le_mul_of_nonneg_left hh hpow_nonneg
  have hmain : X ≤ (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) * (4 * mbCost I m * mbFloor d m) := by
    calc X ≤ (Real.sqrt X)^2 := hXsq
      _ ≤ ((2 * (1 + (r:ℝ)))^m * h)^2 := hsq
      _ = (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) * h^2 := hexpand
      _ ≤ _ := hstep

  have hK := coeff_le I m hm
  have hrearr : (2:ℝ)^(2*m) * (1 + (r:ℝ))^(2*m) * (4 * mbCost I m * mbFloor d m)
      = ((4:ℝ)^(m+1) * mbCost I m) * (1 + (r:ℝ))^(2*m) * mbFloor d m := by
    rw [pow_four_succ]
    ring
  rw [hrearr] at hmain
  exact hmain.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hR0) hF0)

end Parisi.MomentBound.Proofs
