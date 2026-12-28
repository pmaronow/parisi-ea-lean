module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

open Parisi

private theorem sixth_root_bound (x : ℝ) (m : ℕ) (hx : 0 ≤ x) (h : (m:ℝ)^6 ≤ x) :
    (m:ℝ) ≤ Real.rpow x (1/6:ℝ) := by
  have hr0 : 0 ≤ x ^ (1/6:ℝ) := Real.rpow_nonneg hx _
  have h1 : (x ^ (1/6:ℝ))^(6:ℕ) = x ^ ((1/6:ℝ) * ((6:ℕ):ℝ)) := by
    rw [Real.rpow_mul hx, Real.rpow_natCast]
  have hr : (x ^ (1/6:ℝ))^(6:ℕ) = x := by
    rw [h1]
    norm_num
  by_contra hlt
  have hlt' : x ^ (1/6:ℝ) < (m:ℝ) := not_le.mp hlt
  have hlt6 : (x ^ (1/6:ℝ))^(6:ℕ) < (m:ℝ)^(6:ℕ) :=
    pow_lt_pow_left₀ hlt' hr0 (by norm_num)
  have hx6 : x < (m:ℝ)^(6:ℕ) := by
    rw [← hr]
    exact hlt6
  exact absurd h (not_le.mpr hx6)

private theorem pins_core (d : Dim) (A m b v : ℕ) (_hA1 : 1 ≤ A)
    (hAx : (A:ℝ) ≤ Real.log d.val)
    (hsmall : 2 * (A:ℝ)^2 * Real.log d.val ≤ Real.rpow d.val (1/8:ℝ))
    (hm4 : 4 ≤ m) (hm20 : (m:ℝ)^20 ≤ A * Real.log d.val)
    (hv : v ≤ A*m^4) (hb : b ≤ A*m^8) :
    Parisi.Spatial.momentRange d m ∧ (v:ℝ) + b ≤ Real.rpow d.val (1/8:ℝ) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hA0 : (0:ℝ) ≤ A := Nat.cast_nonneg A
  have hx0 : 0 ≤ Real.log d.val := le_trans hA0 hAx
  have hAx' : (A:ℝ) * Real.log d.val ≤ Real.log d.val * Real.log d.val :=
    mul_le_mul_of_nonneg_right hAx hx0
  have h12 : (m:ℝ)^12 ≤ (m:ℝ)^20 := pow_le_pow_right₀ hm1 (by norm_num)
  have h8 : (m:ℝ)^8 ≤ (m:ℝ)^20 := pow_le_pow_right₀ hm1 (by norm_num)
  have h4 : (m:ℝ)^4 ≤ (m:ℝ)^8 := pow_le_pow_right₀ hm1 (by norm_num)
  have hsq : ((m:ℝ)^6)^2 ≤ (Real.log d.val)^2 := by
    have e : ((m:ℝ)^6)^2 = (m:ℝ)^12 := by rw [← pow_mul]
    rw [e]
    nlinarith
  have hm6 : (m:ℝ)^6 ≤ Real.log d.val := by
    have hp : (0:ℝ) ≤ (m:ℝ)^6 := pow_nonneg (le_trans zero_le_one hm1) 6
    nlinarith
  have hmom : Parisi.Spatial.momentRange d m := ⟨hm4, sixth_root_bound _ m hx0 hm6⟩
  refine ⟨hmom, ?_⟩
  have hm8 : (m:ℝ)^8 ≤ A * Real.log d.val := le_trans h8 hm20
  have hA8 : (A:ℝ) * (m:ℝ)^8 ≤ A * (A * Real.log d.val) :=
    mul_le_mul_of_nonneg_left hm8 hA0
  have hvR : (v:ℝ) ≤ A * (m:ℝ)^4 := by exact_mod_cast hv
  have hbR : (b:ℝ) ≤ A * (m:ℝ)^8 := by exact_mod_cast hb
  have hm4A : A * (m:ℝ)^4 ≤ A * (m:ℝ)^8 := mul_le_mul_of_nonneg_left h4 hA0
  have hsum : (v:ℝ) + b ≤ 2 * (A * (m:ℝ)^8) := by linarith
  have hfin : 2 * (A * (m:ℝ)^8) ≤ 2 * (A:ℝ)^2 * Real.log d.val := by
    have e : 2 * ((A:ℝ) * (A * Real.log d.val)) = 2 * (A:ℝ)^2 * Real.log d.val := by ring
    linarith
  linarith

public theorem OiVPins : Parisi.oiVPinsStatement := by
  unfold Parisi.oiVPinsStatement
  intro d A m b v hA1 hAx hsmall hm4 hm20 hv hb
  exact pins_core d A m b v hA1 hAx hsmall hm4 hm20 hv hb

end Parisi.OddIteration.Proofs
