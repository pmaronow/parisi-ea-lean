module
public import Parisi.SwapRemainder.Statements.OddTools
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Parisi.SwapRemainder.Proofs

open Filter Topology

private lemma eta_eq_quot (d : Parisi.Dim) :
    Parisi.Spatial.eta d = Real.log (d.val : ℝ) ^ (3 : ℝ) / (d.val : ℝ) ^ (1 / 2 : ℝ) := by
  have hx : (0 : ℝ) ≤ (d.val : ℝ) := Nat.cast_nonneg _
  have key : (d.val : ℝ).rpow (-(1 / 2)) = ((d.val : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hx _
  unfold Parisi.Spatial.eta
  rw [show ((-1 : ℝ) / 2) = -(1 / 2) by norm_num, key,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

private lemma tendsto_quot_real :
    Tendsto (fun x : ℝ => Real.log x ^ (3 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero

private lemma tendsto_cast_dim : Tendsto (fun d : Parisi.Dim => (d.val : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private lemma quot_nonneg (d : Parisi.Dim) :
    0 ≤ Real.log (d.val : ℝ) ^ (3 : ℝ) / (d.val : ℝ) ^ (1 / 2 : ℝ) :=
  div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

public theorem SROddEta : Parisi.SROddEtaStatement := by
  unfold Parisi.SROddEtaStatement
  have hlim : Tendsto (fun d : Parisi.Dim => Real.log (d.val : ℝ) ^ (3 : ℝ) / (d.val : ℝ) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) :=
    tendsto_quot_real.comp tendsto_cast_dim
  have hlt : ∀ᶠ d : Parisi.Dim in atTop,
      Real.log (d.val : ℝ) ^ (3 : ℝ) / (d.val : ℝ) ^ (1 / 2 : ℝ) < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt] with d hd
  rw [eta_eq_quot d]
  have hnn := quot_nonneg d
  constructor <;> linarith

end Parisi.SwapRemainder.Proofs
