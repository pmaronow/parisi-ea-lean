module
public import Parisi.GrowingComparison.Statements.Scales

namespace Parisi.GrowingComparison.Proofs

open Parisi Spatial

private theorem gcPower_one_le_dval (d : Dim) : (1 : ℝ) ≤ (d.val : ℝ) :=
  Nat.one_le_cast.mpr d.pos

private theorem gcPower_rpow_mono {x a b : ℝ} (hx : 1 ≤ x) (h : a ≤ b) :
    Real.rpow x a ≤ Real.rpow x b :=
  Real.rpow_le_rpow_of_exponent_le hx h

private theorem gcPower_budget_mono {d : Dim} {m : ℕ} {a b : ℝ} (h : a ≤ b) :
    budget d a m ≤ budget d b m := by
  unfold Spatial.budget
  apply gcPower_rpow_mono (gcPower_one_le_dval d)
  gcongr

public theorem gcPower : Parisi.gcPowerStatement := by
  unfold Parisi.gcPowerStatement
  intro d p m C D T hm4 hm hT hDC hTC
  have hx : (1 : ℝ) ≤ (d.val : ℝ) := gcPower_one_le_dval d
  have hmR : (m : ℝ) = 2 * (p : ℝ) + 2 := by
    rw [hm]
    push_cast
    ring
  have hp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hm2 : (m : ℝ) / 2 = (p : ℝ) + 1 := by
    rw [hmR]
    ring
  unfold Parisi.gcError Parisi.gcFloor
  refine ⟨gcPower_budget_mono (by linarith), gcPower_budget_mono hTC, ?_, ?_, ?_, ?_⟩
  · apply gcPower_rpow_mono hx
    rw [hm2]
    linarith
  · apply gcPower_rpow_mono hx
    linarith
  · apply gcPower_rpow_mono hx
    rw [hmR]
    linarith
  · apply gcPower_rpow_mono hx
    rw [hmR]
    linarith

end Parisi.GrowingComparison.Proofs
