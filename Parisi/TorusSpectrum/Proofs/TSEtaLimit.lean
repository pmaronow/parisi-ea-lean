module
public import Parisi.TorusSpectrum.Statements.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Parisi.TorusSpectrum.Proofs

open Filter Topology

private lemma eta_eq_quot (d : Parisi.Dim) :
    Parisi.Spatial.eta d =
      Real.log ((d.val : ℕ) : ℝ) ^ (3 : ℝ) / ((d.val : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hx : (0 : ℝ) ≤ ((d.val : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : Real.log ((d.val : ℕ) : ℝ) ^ (3 : ℝ) = Real.log ((d.val : ℕ) : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have hneg : (-1 : ℝ) / 2 = -((1 : ℝ) / 2) := by norm_num
  unfold Parisi.Spatial.eta
  rw [h3, hneg]
  simp only [Real.rpow_eq_pow, Real.rpow_neg hx]
  ring

private lemma quot_tendsto :
    Tendsto (fun d : Parisi.Dim =>
      Real.log ((d.val : ℕ) : ℝ) ^ (3 : ℝ) / ((d.val : ℕ) : ℝ) ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) := by
  have hL : (fun x : ℝ => Real.log x ^ (3 : ℝ)) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ) / 2) (3 : ℝ) (by norm_num)
  have hT : Tendsto (fun d : Parisi.Dim => ((d.val : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  exact hL.tendsto_div_nhds_zero.comp hT

public theorem TSEtaLimit : Parisi.TSEtaLimitStatement := by
  show Tendsto Parisi.Spatial.eta atTop (𝓝 0)
  exact Tendsto.congr (fun d => (eta_eq_quot d).symm) quot_tendsto

end Parisi.TorusSpectrum.Proofs
