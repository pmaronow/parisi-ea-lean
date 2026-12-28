module
public import Parisi.MomentBound.Statements.Scalar

namespace Parisi.MomentBound.Proofs

open Parisi

private lemma mbOrders_rpow_four (D : ℝ) (hD : 0 ≤ D) :
    (Real.rpow D (1/6:ℝ))^(4:ℕ) = Real.rpow D (2/3:ℝ) := by
  have h := Real.rpow_mul_natCast hD (1/6:ℝ) 4
  have e : (1/6:ℝ) * ((4:ℕ):ℝ) = 2/3 := by norm_num
  rw [e] at h
  exact h.symm

private lemma mbOrders_rpow_mono (D : ℝ) (hD : 1 ≤ D) :
    Real.rpow D (1/6:ℝ) ≤ Real.rpow D (1/2:ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hD (by norm_num)

public theorem MbOrders : Parisi.MbOrdersStatement := by
  intro D m hD hm
  have hD1 : (1:ℝ) ≤ D := by linarith
  have hD0 : (0:ℝ) ≤ D := by linarith
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have hsqrt : Real.sqrt D = Real.rpow D (1/2:ℝ) := Real.sqrt_eq_rpow D
  have hmono : Real.rpow D (1/6:ℝ) ≤ Real.sqrt D := by
    rw [hsqrt]
    exact mbOrders_rpow_mono D hD1
  have hmS : (m:ℝ) ≤ Real.sqrt D := hm.trans hmono
  have hs0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
  have h2 : (2:ℝ) ≤ Real.sqrt D := by nlinarith
  have hm4 : (m:ℝ)^4 ≤ Real.rpow D (2/3:ℝ) := by
    rw [← mbOrders_rpow_four D hD0]
    exact pow_le_pow_left₀ hm0 hm 4
  have h2m : 2 * (m:ℝ) ≤ D := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 h2)]
  exact ⟨hm4, h2, hmS, h2m⟩

end Parisi.MomentBound.Proofs
