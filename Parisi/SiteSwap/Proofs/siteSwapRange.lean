module
public import Parisi.SiteSwap.Statements.Moment
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Parisi.SiteSwap.Proofs

open Filter

private theorem tendsto_log_dim :
    Tendsto (fun d : ℕ+ => Real.log (d.val : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

private theorem tendsto_rpow_log_dim :
    Tendsto (fun d : ℕ+ => Real.rpow (Real.log (d.val : ℝ)) (1 / 6 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_log_dim

public theorem siteSwapRange : Parisi.siteSwapRangeStatement := by
  unfold Parisi.siteSwapRangeStatement Parisi.Spatial.momentRange
  have h : ∀ᶠ d : ℕ+ in atTop, (4 : ℝ) ≤ Real.rpow (Real.log (d.val : ℝ)) (1 / 6 : ℝ) :=
    tendsto_rpow_log_dim.eventually (eventually_ge_atTop (4 : ℝ))
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  filter_upwards [h] with d hd
  refine ⟨le_rfl, ?_⟩
  rw [h4]
  exact hd

end Parisi.SiteSwap.Proofs
