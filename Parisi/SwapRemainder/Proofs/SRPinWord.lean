module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

private theorem srWord_nat (A J m n k : ℕ) (hm : 4 ≤ m) (hAJ : A+1 ≤ J) (hn : n ≤ A*m^4) :
    n + k + m ≤ k + J*m^8 := by
  have hm0 : 0 < m := by omega
  have hm1 : m ≤ m^8 := by
    calc m = m^1 := (pow_one m).symm
      _ ≤ m^8 := Nat.pow_le_pow_right hm0 (by norm_num)
  have hm4 : m^4 ≤ m^8 := Nat.pow_le_pow_right hm0 (by norm_num)
  have h1 : n + m ≤ (A+1)*m^8 := by
    calc n + m ≤ A*m^8 + m^8 :=
          Nat.add_le_add (le_trans hn (Nat.mul_le_mul le_rfl hm4)) hm1
      _ = (A+1)*m^8 := by ring
  have h2 : (A+1)*m^8 ≤ J*m^8 := Nat.mul_le_mul hAJ le_rfl
  calc n + k + m = (n + m) + k := by ring
    _ ≤ J*m^8 + k := Nat.add_le_add (le_trans h1 h2) le_rfl
    _ = k + J*m^8 := by ring

private theorem srWord_real (C : ℝ) (J m n k : ℕ) (hC : 0 < C) (hJ8 : 8 ≤ J) (hCJ : 8*C ≤ J)
    (hm : 4 ≤ m) (hNT : (n:ℝ) + k + m ≤ (k:ℝ) + (J:ℝ)*(m:ℝ)^8) :
    8 * (C * ((n:ℝ) + k + m))^(4*m) ≤ ((k:ℝ) + (J:ℝ)*(m:ℝ)^8)^(J*m^3) := by
  set T : ℝ := (k:ℝ) + (J:ℝ)*(m:ℝ)^8 with hTdef
  have hJr : (8:ℝ) ≤ (J:ℝ) := by exact_mod_cast hJ8
  have hm1r : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hmr : (1:ℝ) ≤ (m:ℝ)^8 := one_le_pow₀ hm1r
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hJ0 : (0:ℝ) ≤ (J:ℝ) := by linarith
  have hJm : (J:ℝ) ≤ (J:ℝ)*(m:ℝ)^8 := by
    have := mul_le_mul_of_nonneg_left hmr hJ0
    linarith
  have hT1 : 1 ≤ T := by rw [hTdef]; linarith
  have hT0 : 0 ≤ T := by linarith
  have hCT : 8*C ≤ T := by rw [hTdef]; linarith
  have hX0 : 0 ≤ (n:ℝ) + k + m := by positivity
  have hCX0 : 0 ≤ C * ((n:ℝ) + k + m) := mul_nonneg hC.le hX0

  have h1 : (C * ((n:ℝ) + k + m))^(4*m) ≤ (C*T)^(4*m) :=
    pow_le_pow_left₀ hCX0 (mul_le_mul_of_nonneg_left hNT hC.le) _

  have h5 : (8:ℝ) ≤ 8^(4*m) := by
    calc (8:ℝ) = 8^1 := (pow_one 8).symm
      _ ≤ 8^(4*m) := pow_le_pow_right₀ (by norm_num) (by omega)

  have h6 : (8*C)^(4*m) ≤ T^(4*m) :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hC.le) hCT _
  have h7 : 8 * C^(4*m) ≤ T^(4*m) := by
    calc 8 * C^(4*m) ≤ 8^(4*m) * C^(4*m) :=
          mul_le_mul_of_nonneg_right h5 (pow_nonneg hC.le _)
      _ = (8*C)^(4*m) := (mul_pow 8 C (4*m)).symm
      _ ≤ T^(4*m) := h6

  have h8 : 8 * (C*T)^(4*m) ≤ T^(4*m) * T^(4*m) := by
    rw [mul_pow]
    calc 8 * (C^(4*m) * T^(4*m)) = (8 * C^(4*m)) * T^(4*m) := by ring
      _ ≤ T^(4*m) * T^(4*m) := mul_le_mul_of_nonneg_right h7 (pow_nonneg hT0 _)
  have hsplit : T^(8*m) = T^(4*m) * T^(4*m) := by
    rw [← pow_add]; congr 1; ring

  have hNat : 8*m ≤ J*m^3 := by
    have hm3 : m ≤ m^3 := Nat.le_self_pow (by norm_num) m
    calc 8*m ≤ 8*m^3 := Nat.mul_le_mul le_rfl hm3
      _ ≤ J*m^3 := Nat.mul_le_mul hJ8 le_rfl
  have h9 : T^(8*m) ≤ T^(J*m^3) := pow_le_pow_right₀ hT1 hNat
  calc 8 * (C * ((n:ℝ) + k + m))^(4*m) ≤ 8 * (C*T)^(4*m) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ T^(4*m) * T^(4*m) := h8
    _ = T^(8*m) := hsplit.symm
    _ ≤ T^(J*m^3) := h9

public theorem SRPinWord : Parisi.SRPinWordStatement := by
  unfold Parisi.SRPinWordStatement
  intro C A J hC hAJ hJ8 hCJ m n k hm hn
  have hNat := srWord_nat A J m n k hm hAJ hn
  have hNT : (n:ℝ) + k + m ≤ (k:ℝ) + (J:ℝ)*(m:ℝ)^8 := by exact_mod_cast hNat
  unfold Parisi.Spatial.wordCost
  push_cast
  exact srWord_real C J m n k hC hJ8 hCJ hm hNT

end Parisi.SwapRemainder.Proofs
