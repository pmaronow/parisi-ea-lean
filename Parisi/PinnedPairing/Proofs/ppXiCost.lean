module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

open Parisi

private lemma xiBase_le (A m : ℕ) (y : ℝ) (hy : 0 ≤ y)
    (h : y ≤ Real.exp (((A:ℝ)+2)*(m:ℝ)^3)) :
    y ^ m ≤ Real.exp (((A:ℝ)+2)*(m:ℝ)^4) := by
  calc y ^ m ≤ (Real.exp (((A:ℝ)+2)*(m:ℝ)^3)) ^ m := pow_le_pow_left₀ hy h m
    _ = Real.exp ((m:ℝ) * (((A:ℝ)+2)*(m:ℝ)^3)) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (((A:ℝ)+2)*(m:ℝ)^4) := by congr 1; ring

private lemma exp_mul_exp_eq (A m : ℕ) :
    Real.exp ((m:ℝ)^4) * Real.exp (((A:ℝ)+2)*(m:ℝ)^4)
      = Real.exp (((A:ℝ)+3)*(m:ℝ)^4) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_rpow_eq (a C : ℝ) : (Real.exp a) ^ C = Real.exp (a * C) :=
  (Real.exp_mul a C).symm

private lemma npow_rpow_eq (Q : ℝ) (hQ : 0 ≤ Q) (j : ℕ) (C : ℝ) :
    (Q ^ j) ^ C = Q ^ ((j:ℝ) * C) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hQ]

private lemma ppLarge_one (A : ℕ) (C : ℝ) (hC : 0 < C) : 1 ≤ ppLarge A C := by
  unfold ppLarge
  have := Nat.ceil_pos.mpr hC
  omega

private lemma C_le_ppLarge (A : ℕ) (C : ℝ) : C ≤ (ppLarge A C : ℝ) := by
  unfold ppLarge
  push_cast
  have h1 := Nat.le_ceil C
  have h2 : (0:ℝ) ≤ 3 * (A:ℝ) := by positivity
  linarith

public theorem ppXiCost : Parisi.ppXiCostStatement := by
  unfold Parisi.ppXiCostStatement
  intro A m b n v R k C hC hm hRexp hN _ _
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hP1 : (1:ℝ) ≤ (ppLarge A C : ℝ) := by exact_mod_cast ppLarge_one A C hC
  have hm30 : (0:ℝ) ≤ (m:ℝ)^3 := by positivity
  set Q : ℝ := (k:ℝ) + (ppLarge A C : ℝ) * (m:ℝ)^8 with hQdef
  have hQ1 : (1:ℝ) ≤ Q := by
    have h8 : (1:ℝ) ≤ (m:ℝ)^8 := one_le_pow₀ hm1
    have h := one_le_mul_of_one_le_of_one_le hP1 h8
    have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    rw [hQdef]; linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hN0 : (0:ℝ) ≤ ((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ) := by positivity
  have hNQ : ((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ) ≤ Q := hN
  have hXN : (((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ))^(m^3) ≤ Q^(m^3) :=
    pow_le_pow_left₀ hN0 hNQ _
  have hR1 : (1 + ((4*R+3:ℕ):ℝ))^m ≤ Real.exp (((A:ℝ)+2)*(m:ℝ)^4) :=
    xiBase_le A m _ (by positivity) hRexp
  have hXbd : Real.exp ((m:ℝ)^4) * (((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ))^(m^3)
      * (1 + ((4*R+3:ℕ):ℝ))^m
      ≤ Real.exp (((A:ℝ)+3)*(m:ℝ)^4) * Q^(m^3) := by
    calc Real.exp ((m:ℝ)^4) * (((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ))^(m^3)
          * (1 + ((4*R+3:ℕ):ℝ))^m
        ≤ Real.exp ((m:ℝ)^4) * Q^(m^3) * Real.exp (((A:ℝ)+2)*(m:ℝ)^4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXN (Real.exp_nonneg _)) hR1
            (by positivity) (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hQ0 _))
      _ = Real.exp (((A:ℝ)+3)*(m:ℝ)^4) * Q^(m^3) := by
          rw [← exp_mul_exp_eq A m]; ring
  have hX0 : 0 ≤ Real.exp ((m:ℝ)^4) * (((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ))^(m^3)
      * (1 + ((4*R+3:ℕ):ℝ))^m := by positivity
  have hCexp : (m:ℝ)^3 * C ≤ (ppLarge A C : ℝ) * (m:ℝ)^3 := by
    have h := mul_le_mul_of_nonneg_left (C_le_ppLarge A C) hm30
    rw [mul_comm (ppLarge A C : ℝ) ((m:ℝ)^3)]
    exact h
  have hexp2 : (((m^3:ℕ):ℝ)) * C ≤ (((ppLarge A C * m^3 : ℕ)) : ℝ) := by
    push_cast
    exact hCexp
  have hXeq : Parisi.Spatial.Xi m (n+k) (v+b) (4*R+3)
      = Real.exp ((m:ℝ)^4) * (((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ))^(m^3)
          * (1 + ((4*R+3:ℕ):ℝ))^m := rfl
  have hPoly : Parisi.ppPoly (ppLarge A C) m k = Q ^ (ppLarge A C * m^3) := rfl
  rw [hXeq, hPoly]
  calc (Real.exp ((m:ℝ)^4) * (((n+k:ℕ):ℝ) + ((v+b:ℕ):ℝ))^(m^3)
          * (1 + ((4*R+3:ℕ):ℝ))^m) ^ C
      ≤ (Real.exp (((A:ℝ)+3)*(m:ℝ)^4) * Q^(m^3)) ^ C :=
        Real.rpow_le_rpow hX0 hXbd hC.le
    _ = Real.exp (((A:ℝ)+3)*(m:ℝ)^4) ^ C * (Q^(m^3)) ^ C :=
        Real.mul_rpow (Real.exp_nonneg _) (pow_nonneg hQ0 _)
    _ = Real.exp (((A:ℝ)+3)*(m:ℝ)^4 * C) * Q ^ (((m^3:ℕ):ℝ) * C) := by
        rw [exp_rpow_eq, npow_rpow_eq Q hQ0]
    _ ≤ Real.exp (((A:ℝ)+3)*(m:ℝ)^4 * C) * Q ^ (((ppLarge A C * m^3 : ℕ)) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 hexp2)
          (Real.exp_nonneg _)
    _ = Real.exp (C*((A:ℝ)+3)*(m:ℝ)^4) * Q ^ (ppLarge A C * m^3) := by
        rw [Real.rpow_natCast, show ((A:ℝ)+3)*(m:ℝ)^4*C = C*((A:ℝ)+3)*(m:ℝ)^4 by ring]

end Parisi.PinnedPairing.Proofs
