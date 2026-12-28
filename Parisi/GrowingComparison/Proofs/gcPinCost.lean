module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

open Parisi.Spatial

theorem gcPinCost_dim_one_le (d : Dim) : (1:ℝ) ≤ (d.val : ℝ) := by
  have h : 1 ≤ d.val := d.pos
  exact_mod_cast h

theorem gcPinCost_dim_pos (d : Dim) : (0:ℝ) < (d.val : ℝ) :=
  lt_of_lt_of_le zero_lt_one (gcPinCost_dim_one_le d)

theorem gcPinCost_pin_eq (U : ℝ) (b : ℕ) :
    pinCost U b 2 0 = Real.exp (U * (b:ℝ) * (((2:ℕ):ℝ) + 0 + 1)^2) := rfl

theorem gcPinCost_budget_eq (d : Dim) (C : ℝ) (m : ℕ) :
    budget d C m = Real.exp (Real.log (d.val:ℝ) * (C / (m:ℝ))) := by
  unfold budget
  exact Real.rpow_def_of_pos (gcPinCost_dim_pos d) _

public theorem gcPinCost : Parisi.gcPinCostStatement := by
  unfold Parisi.gcPinCostStatement
  intro d m b U C hm hU hUC hmx hbx
  have hd1 : (1:ℝ) ≤ (d.val:ℝ) := gcPinCost_dim_one_le d
  have hx : 0 ≤ Real.log (d.val:ℝ) := Real.log_nonneg hd1
  have hmpos : (0:ℝ) < (m:ℝ) := by
    have h4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have hss : Real.sqrt (Real.log (d.val:ℝ)) * Real.sqrt (Real.log (d.val:ℝ))
      = Real.log (d.val:ℝ) := Real.mul_self_sqrt hx
  have hbm : (b:ℝ) * (m:ℝ) ≤ Real.log (d.val:ℝ) := by
    calc (b:ℝ) * (m:ℝ)
        ≤ Real.sqrt (Real.log (d.val:ℝ)) * Real.sqrt (Real.log (d.val:ℝ)) :=
          mul_le_mul hbx hmx hm0 (Real.sqrt_nonneg _)
      _ = Real.log (d.val:ℝ) := hss
  have key : U * (b:ℝ) * 9 * (m:ℝ) ≤ C * Real.log (d.val:ℝ) := by
    calc U * (b:ℝ) * 9 * (m:ℝ)
        = (9 * U) * ((b:ℝ) * (m:ℝ)) := by ring
      _ ≤ (9 * U) * Real.log (d.val:ℝ) :=
          mul_le_mul_of_nonneg_left hbm (by linarith)
      _ ≤ C * Real.log (d.val:ℝ) :=
          mul_le_mul_of_nonneg_right hUC hx
  have h9 : (((2:ℕ):ℝ) + 0 + 1)^2 = (9:ℝ) := by norm_num
  have hreg : Real.log (d.val:ℝ) * (C / (m:ℝ))
      = (C * Real.log (d.val:ℝ)) / (m:ℝ) := by ring
  rw [gcPinCost_pin_eq, gcPinCost_budget_eq, Real.exp_le_exp, hreg,
    le_div_iff₀ hmpos, h9]
  linarith [key]

end Parisi.GrowingComparison.Proofs
