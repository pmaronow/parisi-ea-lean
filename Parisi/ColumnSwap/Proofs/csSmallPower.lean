module
public import Parisi.ColumnSwap.Statements.Columns

namespace Parisi.ColumnSwap.Proofs

theorem four_mul_two_pow_le_eight_pow (j : ℕ) (hj : 1 ≤ j) :
    (4:ℝ) * 2 ^ j ≤ 8 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h8 : (0:ℝ) ≤ 8 ^ n := by positivity
    rw [pow_succ, pow_succ]
    linarith

theorem key_bound (D : ℝ) (hD : 1 ≤ D) (k v j : ℕ) (hj : 1 ≤ j) (hkv : k ≤ v)
    (hs : (v:ℝ) * 8 ^ j ≤ D ^ (1/4 : ℝ)) :
    4 * (k:ℝ) * 2 ^ j ≤ D ^ (1/2 : ℝ) := by
  have h4 := four_mul_two_pow_le_eight_pow j hj
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hkv' : (k:ℝ) ≤ v := Nat.cast_le.mpr hkv
  have h8 : (0:ℝ) ≤ 8 ^ j := by positivity
  have hmono : D ^ (1/4 : ℝ) ≤ D ^ (1/2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  calc 4 * (k:ℝ) * 2 ^ j = k * (4 * 2 ^ j) := by ring
    _ ≤ k * 8 ^ j := mul_le_mul_of_nonneg_left h4 hk
    _ ≤ v * 8 ^ j := mul_le_mul_of_nonneg_right hkv' h8
    _ ≤ D ^ (1/4 : ℝ) := hs
    _ ≤ D ^ (1/2 : ℝ) := hmono

theorem small_power_real (D : ℝ) (hD : 1 ≤ D) (hlog : 1 ≤ Real.log D) (k v j : ℕ)
    (hj : 1 ≤ j) (hkv : k ≤ v) (hs : (v:ℝ) * 8 ^ j ≤ D ^ (1/4 : ℝ)) :
    4 * (k:ℝ) * (2 ^ j / D) ≤ D ^ ((-1:ℝ)/2) ∧
    D ^ ((-1:ℝ)/2) ≤ D ^ ((-1:ℝ)/2) * (Real.log D) ^ 3 := by
  have hDpos : 0 < D := by linarith
  have hkey := key_bound D hD k v j hj hkv hs
  have hsplit : D ^ ((-1:ℝ)/2) * D = D ^ (1/2 : ℝ) := by
    rw [show (1/2 : ℝ) = (-1:ℝ)/2 + 1 by norm_num, Real.rpow_add hDpos, Real.rpow_one]
  have hpos : 0 < D ^ ((-1:ℝ)/2) := by positivity
  have hpow3 : 1 ≤ (Real.log D) ^ 3 := one_le_pow₀ hlog
  constructor
  · have hrw : 4 * (k:ℝ) * (2 ^ j / D) = (4 * (k:ℝ) * 2 ^ j) / D := by ring
    rw [hrw, div_le_iff₀ hDpos, hsplit]
    exact hkey
  · exact le_mul_of_one_le_right hpos.le hpow3

public theorem csSmallPower : Parisi.csSmallPowerStatement := by
  unfold Parisi.csSmallPowerStatement
  intro d k v j hsc hkv hsm hj
  have hsc' : 0 ≤ 2 * Parisi.Spatial.eta d ∧ 2 * Parisi.Spatial.eta d ≤ 1 ∧
      1 ≤ Real.log (d.val : ℝ) := hsc
  have hd1 : 1 ≤ d.val := by have := d.pos; omega
  have hD : (1:ℝ) ≤ (d.val : ℝ) := by exact_mod_cast hd1
  have hj1 : 1 ≤ j := hj
  have hj0 : j ≠ 0 := by omega
  unfold Parisi.ColumnSwap.tailRate Parisi.Spatial.wRow Parisi.Spatial.eta
  simp only [hj0, ↓reduceIte]
  exact small_power_real (d.val : ℝ) hD hsc'.2.2 k v j hj1 hkv hsm

end Parisi.ColumnSwap.Proofs
