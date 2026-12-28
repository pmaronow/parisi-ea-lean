module
public import Parisi.SwapRemainder.Statements.PinSum

namespace Parisi.SwapRemainder.Proofs

private theorem sr_one_le_dim (d : Dim) : (1:ℝ) ≤ (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

private theorem sr_log_dim_nonneg (d : Dim) : 0 ≤ Real.log (d.val : ℝ) :=
  Real.log_nonneg (sr_one_le_dim d)

private theorem sr_regime_mono (d : Dim) (A J m b n : ℕ) (hAJ : A ≤ J)
    (h : Parisi.Spatial.regime d A m b n) : Parisi.Spatial.regime d J m b n := by
  unfold Parisi.Spatial.regime at h ⊢
  obtain ⟨hA, hm, hn, hlog, hnA, hbA⟩ := h
  have hAJr : (A:ℝ) ≤ (J:ℝ) := Nat.cast_le.mpr hAJ
  refine ⟨le_trans hA hAJ, hm, hn, ?_, ?_, ?_⟩
  · exact le_trans hlog (mul_le_mul_of_nonneg_right hAJr (sr_log_dim_nonneg d))
  · exact le_trans hnA (Nat.mul_le_mul hAJ le_rfl)
  · exact le_trans hbA (Nat.mul_le_mul hAJ le_rfl)

public theorem SRPinRegime : Parisi.SRPinRegimeStatement := by
  unfold Parisi.SRPinRegimeStatement
  intro d A J m b n hAJ hreg
  exact sr_regime_mono d A J m b n hAJ hreg

end Parisi.SwapRemainder.Proofs
