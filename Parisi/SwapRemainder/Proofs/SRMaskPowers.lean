module
public import Parisi.SwapRemainder.Statements.Mask

namespace Parisi.SwapRemainder.Proofs

private lemma srPow_two_bound (m : ℕ) : (m:ℝ)^8 ≤ (2:ℝ)^(8*m) := by
  have h1 : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have h2 : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast h1
  calc (m:ℝ)^8 ≤ ((2:ℝ)^m)^8 := pow_le_pow_left₀ (Nat.cast_nonneg m) h2 8
    _ = (2:ℝ)^(8*m) := by rw [← pow_mul, mul_comm m 8]

private lemma srPow_eight_bound (m : ℕ) : (2:ℝ)^(4*m) * (m:ℝ)^8 ≤ (8:ℝ)^(4*m) := by
  calc (2:ℝ)^(4*m) * (m:ℝ)^8 ≤ (2:ℝ)^(4*m) * (2:ℝ)^(8*m) :=
        mul_le_mul_of_nonneg_left (srPow_two_bound m) (by positivity)
    _ = (8:ℝ)^(4*m) := by
        rw [← pow_add, show (8:ℝ) = 2^3 by norm_num, ← pow_mul]
        ring_nf

public theorem SRMaskPowers : Parisi.SRMaskPowersStatement := by
  intro d A m q n v R j hext hsmall hj
  obtain ⟨⟨hA, hm, -, -, -, hqA⟩, hv1, hvA, -⟩ := hext
  have hA' : (0:ℝ) ≤ A := Nat.cast_nonneg A
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hqR : (q:ℝ) ≤ A * (m:ℝ)^8 := by exact_mod_cast hqA
  have hvR : (v:ℝ) ≤ A * (m:ℝ)^4 := by exact_mod_cast hvA
  have hv1R : (1:ℝ) ≤ v := by exact_mod_cast hv1
  have hm4 : (m:ℝ)^4 ≤ (m:ℝ)^8 := pow_le_pow_right₀ hmR (by norm_num)
  have hAm : A * (m:ℝ)^4 ≤ A * (m:ℝ)^8 := mul_le_mul_of_nonneg_left hm4 hA'
  have hsum : 2 * (q:ℝ) + 4 * (v:ℝ) ≤ 6 * A * (m:ℝ)^8 := by linarith
  have hjR : (2:ℝ)^j ≤ (2:ℝ)^(4*m) := pow_le_pow_right₀ (by norm_num) hj
  have hsmallR : (v:ℝ) * (8:ℝ)^(4*m) ≤ Real.rpow d.val (1/4:ℝ) := hsmall
  have hr : (0:ℝ) ≤ Real.rpow d.val (1/4:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h8 : (8:ℝ)^(4*m) ≤ Real.rpow d.val (1/4:ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) hv1R) hsmallR
  have key : (2:ℝ)^j * (2 * (q:ℝ) + 4 * (v:ℝ)) ≤ 8 * (A:ℝ) * Real.rpow d.val (1/4:ℝ) := by
    calc (2:ℝ)^j * (2 * (q:ℝ) + 4 * (v:ℝ))
        ≤ (2:ℝ)^(4*m) * (6 * A * (m:ℝ)^8) :=
          mul_le_mul hjR hsum (by positivity) (by positivity)
      _ = 6 * (A:ℝ) * ((2:ℝ)^(4*m) * (m:ℝ)^8) := by ring
      _ ≤ 6 * (A:ℝ) * (8:ℝ)^(4*m) :=
          mul_le_mul_of_nonneg_left (srPow_eight_bound m) (by positivity)
      _ ≤ 6 * (A:ℝ) * Real.rpow d.val (1/4:ℝ) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ 8 * (A:ℝ) * Real.rpow d.val (1/4:ℝ) := by nlinarith
  have hD : (0:ℝ) < d.val := by exact_mod_cast d.pos
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right key hD.le

end Parisi.SwapRemainder.Proofs
