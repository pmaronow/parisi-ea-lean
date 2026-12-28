module
public import Parisi.SiteSwap.Statements.Moment

namespace Parisi.SiteSwap.Proofs

open Parisi

private lemma sqrt_natCast_pow_eight (n : ℕ) :
    Real.sqrt (n : ℝ) ^ 8 = (n : ℝ) ^ 4 := by
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma rpow_neg_four_mul (n : ℕ) (hn : 0 < n) :
    Real.rpow (n : ℝ) (-((4 : ℕ) : ℝ)) * (n : ℝ) ^ 4 = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  show (n : ℝ) ^ (-((4 : ℕ) : ℝ)) * (n : ℝ) ^ 4 = 1
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ hn')]

private lemma siteSwap_key (C a : ℝ) (n : ℕ) (hn : 0 < n)
    (h : a ^ 8 ≤ Real.exp (C * ((4 : ℕ) : ℝ) ^ 5) *
      (1 + ((1 : ℕ) : ℝ)) ^ (2 * 4) * Real.rpow (n : ℝ) (-((4 : ℕ) : ℝ))) :
    a ≤ (2 * Real.exp (C * ((4 : ℕ) : ℝ) ^ 5 / 8)) / Real.sqrt (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hD0 : 0 ≤ 2 * Real.exp (C * ((4 : ℕ) : ℝ) ^ 5 / 8) := by positivity
  rw [le_div_iff₀ hs]
  apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hD0
  have hsq : (a * Real.sqrt (n : ℝ)) ^ 8 = a ^ 8 * (n : ℝ) ^ 4 := by
    rw [mul_pow, sqrt_natCast_pow_eight]
  have hpow : (2 * Real.exp (C * ((4 : ℕ) : ℝ) ^ 5 / 8)) ^ 8 =
      256 * Real.exp (C * ((4 : ℕ) : ℝ) ^ 5) := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((8 : ℕ) : ℝ) * (C * ((4 : ℕ) : ℝ) ^ 5 / 8) = C * ((4 : ℕ) : ℝ) ^ 5 by
        push_cast; ring]
    norm_num
  have hR := rpow_neg_four_mul n hn
  have hnum : (1 + ((1 : ℕ) : ℝ)) ^ (2 * 4) = 256 := by norm_num
  rw [hsq, hpow]
  have hbound : a ^ 8 * (n : ℝ) ^ 4 ≤
      Real.exp (C * ((4 : ℕ) : ℝ) ^ 5) * (1 + ((1 : ℕ) : ℝ)) ^ (2 * 4) *
        Real.rpow (n : ℝ) (-((4 : ℕ) : ℝ)) * (n : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_right h (by positivity)
  calc a ^ 8 * (n : ℝ) ^ 4
      ≤ Real.exp (C * ((4 : ℕ) : ℝ) ^ 5) * (1 + ((1 : ℕ) : ℝ)) ^ (2 * 4) *
          Real.rpow (n : ℝ) (-((4 : ℕ) : ℝ)) * (n : ℝ) ^ 4 := hbound
    _ = Real.exp (C * ((4 : ℕ) : ℝ) ^ 5) * (1 + ((1 : ℕ) : ℝ)) ^ (2 * 4) *
          (Real.rpow (n : ℝ) (-((4 : ℕ) : ℝ)) * (n : ℝ) ^ 4) := by ring
    _ = 256 * Real.exp (C * ((4 : ℕ) : ℝ) ^ 5) := by
          rw [hR, hnum]; ring

public theorem siteSwapRoot : Parisi.siteSwapRootStatement := by
  unfold Parisi.siteSwapRootStatement
  intro C
  refine ⟨2 * Real.exp (C * ((4 : ℕ) : ℝ) ^ 5 / 8), by positivity, ?_⟩
  intro d a h
  exact siteSwap_key C a d.val d.pos h

end Parisi.SiteSwap.Proofs
