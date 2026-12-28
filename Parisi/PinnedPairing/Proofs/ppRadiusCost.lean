module
public import Parisi.PinnedPairing.Statements.Costs

namespace Parisi.PinnedPairing.Proofs

public theorem ppRadiusCost : Parisi.ppRadiusCostStatement := by
  unfold Parisi.ppRadiusCostStatement
  intro A m R hm hlog
  have h4 : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : (0:ℝ) < 2 + (R:ℝ) := by positivity

  have h1 : 2 + (R:ℝ) ≤ Real.exp ((A:ℝ) * (m:ℝ)^3) :=
    (Real.log_le_iff_le_exp hpos).1 hlog

  have hsq : (16:ℝ) ≤ (m:ℝ) * (m:ℝ) := by nlinarith
  have hcube : (64:ℝ) ≤ (m:ℝ)^3 := by
    have : (m:ℝ)^3 = (m:ℝ) * (m:ℝ) * (m:ℝ) := by ring
    nlinarith
  have h2 : (4:ℝ) ≤ Real.exp (2 * (m:ℝ)^3) := by
    have := Real.add_one_le_exp (2 * (m:ℝ)^3)
    linarith

  have hsplit : ((A:ℝ) + 2) * (m:ℝ)^3 = (A:ℝ) * (m:ℝ)^3 + 2 * (m:ℝ)^3 := by ring
  rw [hsplit, Real.exp_add]
  have hprod : (2 + (R:ℝ)) * 4 ≤ Real.exp ((A:ℝ) * (m:ℝ)^3) * Real.exp (2 * (m:ℝ)^3) :=
    mul_le_mul h1 h2 (by norm_num) (Real.exp_pos _).le
  push_cast
  linarith
