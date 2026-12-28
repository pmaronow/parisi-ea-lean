module
public import Parisi.GrowingComparison.Statements.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

namespace Parisi.GrowingComparison.Proofs

open Filter

private theorem tendsto_dim_real :
    Tendsto (fun d : Parisi.Dim => (d.val : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private theorem tendsto_log_dim :
    Tendsto (fun d : Parisi.Dim => Real.log (d.val : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_dim_real

private theorem tendsto_root_log_dim :
    Tendsto (fun d : Parisi.Dim => Real.log (d.val : ℝ) ^ (1/20 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/20)).comp tendsto_log_dim

private theorem rounds_ge (a : ℝ) (ha : 0 < a) (d : Parisi.Dim)
    (hg : 0 ≤ Real.log (d.val : ℝ) ^ (1/20 : ℝ)) :
    Real.log (d.val : ℝ) ^ (1/20 : ℝ) ≤ (Parisi.Spatial.rounds a d : ℝ) := by
  have hfac : (1 : ℝ) ≤ a + 1 := by linarith
  have hle : Real.log (d.val : ℝ) ^ (1/20 : ℝ) ≤ (a + 1) * Real.log (d.val : ℝ) ^ (1/20 : ℝ) :=
    le_mul_of_one_le_left hg hfac
  have hceil : (a + 1) * Real.log (d.val : ℝ) ^ (1/20 : ℝ) ≤
      (⌈(a + 1) * Real.log (d.val : ℝ) ^ (1/20 : ℝ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hr : Parisi.Spatial.rounds a d =
      ⌈(a + 1) * Real.log (d.val : ℝ) ^ (1/20 : ℝ)⌉₊ := rfl
  rw [hr]
  exact le_trans hle hceil

private theorem order_ge (a C : ℝ) (ha : 0 < a) (d : Parisi.Dim)
    (hC : max C 0 ≤ Real.log (d.val : ℝ) ^ (1/20 : ℝ)) :
    C ≤ (Parisi.Spatial.order a d : ℝ) := by
  have hg : 0 ≤ Real.log (d.val : ℝ) ^ (1/20 : ℝ) := le_trans (le_max_right C 0) hC
  have hr := rounds_ge a ha d hg
  have hC' : C ≤ Real.log (d.val : ℝ) ^ (1/20 : ℝ) := le_trans (le_max_left C 0) hC
  have hord : (Parisi.Spatial.order a d : ℝ) = 2 * (Parisi.Spatial.rounds a d : ℝ) + 2 := by
    simp [Parisi.Spatial.order]
  have hnn : (0 : ℝ) ≤ (Parisi.Spatial.rounds a d : ℝ) := Nat.cast_nonneg _
  rw [hord]
  linarith

private theorem eventually_threshold (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ d : Parisi.Dim in atTop, 32 ≤ Real.log (d.val : ℝ) ∧ C ≤ (Parisi.Spatial.order a d : ℝ) := by
  have h1 : ∀ᶠ d : Parisi.Dim in atTop, 32 ≤ Real.log (d.val : ℝ) :=
    tendsto_log_dim.eventually_ge_atTop 32
  have h2 : ∀ᶠ d : Parisi.Dim in atTop,
      max C 0 ≤ Real.log (d.val : ℝ) ^ (1/20 : ℝ) :=
    tendsto_root_log_dim.eventually_ge_atTop (max C 0)
  filter_upwards [h1, h2] with d hd1 hd2
  exact ⟨hd1, order_ge a C ha d hd2⟩

public theorem gcThreshold : Parisi.gcThresholdStatement := by
  intro a C ha
  exact eventually_threshold a C ha

end Parisi.GrowingComparison.Proofs
