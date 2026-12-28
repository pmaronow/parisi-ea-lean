module
public import Parisi.TorusSpectrum.Statements.Rank
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Parisi.TorusSpectrum.Proofs

open Filter

private lemma TSEtaLower_one_le_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

private lemma TSEtaLower_bound {x : ℝ} (hx : 3 ≤ x) :
    1 / (2 * x) ≤ Real.rpow x ((-1 : ℝ) / 2) * (Real.log x) ^ 3 := by
  have hpos : 0 < x := by linarith
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
  have hrpow : Real.rpow x ((-1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, show ((-1 : ℝ) / 2) = -(1 / 2) by norm_num]
    exact Real.rpow_neg hpos.le _
  have hcube : 1 ≤ (Real.log x) ^ 3 := one_le_pow₀ (TSEtaLower_one_le_log hx)
  have hle : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.2 (Or.inr (by linarith))
  rw [hrpow]
  calc 1 / (2 * x) ≤ 1 / Real.sqrt x := one_div_le_one_div_of_le hsq (by linarith)
    _ = (Real.sqrt x)⁻¹ := one_div _
    _ ≤ (Real.sqrt x)⁻¹ * (Real.log x) ^ 3 :=
        le_mul_of_one_le_right (inv_nonneg.mpr hsq.le) hcube

public theorem TSEtaLower : Parisi.TSEtaLowerStatement := by
  unfold Parisi.TSEtaLowerStatement
  refine Filter.eventually_atTop.2 ⟨3, fun d hd => ?_⟩
  have h3n : (3 : ℕ) ≤ d.val := (PNat.coe_le_coe 3 d).2 hd
  have h3 : (3 : ℝ) ≤ (d.val : ℝ) := by exact_mod_cast h3n
  unfold Parisi.Spatial.eta
  exact TSEtaLower_bound h3

end Parisi.TorusSpectrum.Proofs
