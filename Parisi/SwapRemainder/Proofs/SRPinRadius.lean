module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

private lemma radius_one_add_le (R : ℕ) : 1 + 3 * (R:ℝ) ≤ (2 + (R:ℝ))^2 := by
  have hR : (0:ℝ) ≤ (R:ℝ) := Nat.cast_nonneg R
  nlinarith

private lemma radius_log_le (A m R : ℕ)
    (hlog : Real.log (2 + (R:ℝ)) ≤ (A:ℝ) * (m:ℝ)^3) :
    Real.log (1 + 3 * (R:ℝ)) ≤ 2 * ((A:ℝ) * (m:ℝ)^3) := by
  have hpos : (0:ℝ) < 1 + 3 * (R:ℝ) := by positivity
  have hpos2 : (0:ℝ) < (2 + (R:ℝ))^2 := by positivity
  have h1 : Real.log (1 + 3 * (R:ℝ)) ≤ Real.log ((2 + (R:ℝ))^2) :=
    Real.log_le_log hpos (radius_one_add_le R)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

public theorem SRPinRadius : Parisi.SRPinRadiusStatement := by
  unfold Parisi.SRPinRadiusStatement
  intro d A m b n v R hext
  obtain ⟨hreg, _, _, hlogR⟩ := hext
  obtain ⟨hA, hm4, _, hbig, _, _⟩ := hreg
  have hA' : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by
    have : 1 ≤ m := le_trans (by norm_num) hm4
    exact_mod_cast this
  have hmpos : (0:ℝ) < (m:ℝ) := by linarith
  have hDpos : (0:ℝ) < ((d.val : ℕ) : ℝ) := by exact_mod_cast d.pos

  have hkey : (m:ℝ)^5 ≤ (A:ℝ) * Real.log ((d.val : ℕ) : ℝ) :=
    le_trans (pow_le_pow_right₀ hm1 (by norm_num)) hbig
  have hL := radius_log_le A m R hlogR
  have hx : (0:ℝ) < (1 + 3 * (R:ℝ))^m := by positivity
  have hy : (0:ℝ) < ((d.val : ℕ) : ℝ) ^ ((2 * (A:ℝ)^2) / (m:ℝ)) :=
    Real.rpow_pos_of_pos hDpos _
  show (1 + 3 * (R:ℝ))^m ≤ ((d.val : ℕ) : ℝ) ^ ((2 * (A:ℝ)^2) / (m:ℝ))
  refine (Real.log_le_log_iff hx hy).mp ?_
  rw [Real.log_pow, Real.log_rpow hDpos]
  have e : (2 * (A:ℝ)^2 / (m:ℝ)) * Real.log ((d.val : ℕ) : ℝ)
      = (2 * (A:ℝ)^2 * Real.log ((d.val : ℕ) : ℝ)) / (m:ℝ) := by ring
  rw [e, le_div_iff₀ hmpos]
  have h1 : (m:ℝ)^2 * Real.log (1 + 3 * (R:ℝ))
      ≤ (m:ℝ)^2 * (2 * ((A:ℝ) * (m:ℝ)^3)) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have h2 : (2 * (A:ℝ)) * (m:ℝ)^5
      ≤ (2 * (A:ℝ)) * ((A:ℝ) * Real.log ((d.val : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hkey (by positivity)
  nlinarith [h1, h2]

end Parisi.SwapRemainder.Proofs
