module
public import Parisi.MomentBound.Statements.Scalar
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Parisi.MomentBound.Proofs

open Filter

private theorem tendsto_log_dim :
    Tendsto (fun d : ℕ+ => Real.log (d.val : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

private theorem tendsto_rpow_log_dim (y : ℝ) (hy : 0 < y) :
    Tendsto (fun d : ℕ+ => Real.rpow (Real.log (d.val : ℝ)) y) atTop atTop :=
  (tendsto_rpow_atTop hy).comp tendsto_log_dim

private theorem tendsto_cube_exp_quarter :
    Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-x / 4)) atTop (nhds 0) := by
  have hg := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have hq : Tendsto (fun x : ℝ => x / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have h := (hg.comp hq).const_mul 64
  rw [mul_zero] at h
  refine h.congr (fun x => ?_)
  simp only [Function.comp_apply]
  rw [← neg_div]
  ring

public theorem MbLogs : Parisi.MbLogsStatement := by
  unfold Parisi.MbLogsStatement Parisi.mbLarge Parisi.Spatial.momentRange
  intro K
  have h16 : ∀ᶠ d : ℕ+ in atTop, (16 : ℝ) ≤ Real.log (d.val : ℝ) :=
    tendsto_log_dim.eventually_ge_atTop 16
  have h3 : ∀ᶠ d : ℕ+ in atTop, 4 * (K + 8) ≤ Real.rpow (Real.log (d.val : ℝ)) (1 / 3 : ℝ) :=
    (tendsto_rpow_log_dim (1 / 3) (by norm_num)).eventually_ge_atTop _
  have hE : ∀ᶠ d : ℕ+ in atTop,
      Real.log (d.val : ℝ) ^ 3 * Real.exp (-Real.log (d.val : ℝ) / 4) ≤ 1 :=
    ((tendsto_cube_exp_quarter.comp tendsto_log_dim).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun d hd => Set.mem_Iic.mp hd
  have h2 : ∀ᶠ d : ℕ+ in atTop, (2 : ℝ) ≤ Real.rpow (Real.log (d.val : ℝ)) (9 / 20 : ℝ) :=
    (tendsto_rpow_log_dim (9 / 20) (by norm_num)).eventually_ge_atTop _
  have h4 : ∀ᶠ d : ℕ+ in atTop, (4 : ℝ) ≤ Real.rpow (Real.log (d.val : ℝ)) (1 / 6 : ℝ) :=
    (tendsto_rpow_log_dim (1 / 6) (by norm_num)).eventually_ge_atTop _
  filter_upwards [h16, h3, hE, h2, h4] with d e16 e3 eE e2 e4
  have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
  refine ⟨⟨e16, e3, eE, e2⟩, le_rfl, ?_⟩
  rw [hcast]
  exact e4

end Parisi.MomentBound.Proofs
