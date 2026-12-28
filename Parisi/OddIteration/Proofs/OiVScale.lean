module
public import Parisi.OddIteration.Statements.Envelope

namespace Parisi.OddIteration.Proofs

open Filter

private lemma oi_key_bound (x K : ℝ) (hx0 : 0 ≤ x) (hK : 256 * K ≤ x) :
    K * x ≤ Real.exp (x * (1 / 8)) := by
  have hy0 : 0 ≤ x / 16 := div_nonneg hx0 (by norm_num)
  have hyexp : x / 16 ≤ Real.exp (x / 16) := by
    linarith [Real.add_one_le_exp (x / 16)]
  have hsq : (x / 16) ^ 2 ≤ Real.exp (x / 16) ^ 2 :=
    pow_le_pow_left₀ hy0 hyexp 2
  have hexp2 : Real.exp (x / 16) ^ 2 = Real.exp (x * (1 / 8)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hKx : K * x ≤ (x / 16) ^ 2 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hK)]
  linarith

private lemma oi_log_dim_tendsto :
    Tendsto (fun d : ℕ+ => Real.log ((d : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

public theorem OiVScale : Parisi.oiVScaleStatement := by
  unfold Parisi.oiVScaleStatement
  intro H K
  filter_upwards [oi_log_dim_tendsto.eventually_ge_atTop
    (max H (max 0 (256 * K)))] with d hd
  have hH : H ≤ Real.log ((d : ℕ) : ℝ) :=
    le_trans (le_max_left _ _) hd
  have h0 : 0 ≤ Real.log ((d : ℕ) : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hK : 256 * K ≤ Real.log ((d : ℕ) : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hpos : (0 : ℝ) < ((d : ℕ) : ℝ) := by
    exact_mod_cast d.pos
  have hrpow : ((d : ℕ) : ℝ).rpow (1 / 8 : ℝ) =
      Real.exp (Real.log ((d : ℕ) : ℝ) * (1 / 8 : ℝ)) :=
    Real.rpow_def_of_pos hpos _
  refine ⟨hH, ?_⟩
  rw [hrpow]
  exact oi_key_bound _ K h0 hK

end Parisi.OddIteration.Proofs
