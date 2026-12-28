module
public import Parisi.Scales.Statements.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

namespace Parisi.Scales.Proofs

open Filter Topology

private lemma eventually_coeff_le (a c : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, c + 1 ≤ a * Real.rpow x (1 / 20) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (1 / 20 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : Tendsto (fun x : ℝ => a * x ^ (1 / 20 : ℝ)) atTop atTop :=
    h1.const_mul_atTop ha
  exact h2.eventually_ge_atTop (c + 1)

public theorem scalesDrift : Parisi.scalesDriftStatement := by
  intro a ha C
  filter_upwards [eventually_coeff_le a C ha, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have h1 : C - a * Real.rpow x (1 / 20) ≤ -1 := by linarith
  have h2 : x * (C - a * Real.rpow x (1 / 20)) ≤ x * -1 :=
    mul_le_mul_of_nonneg_left h1 hx0
  rw [mul_neg_one] at h2
  exact h2

end Parisi.Scales.Proofs
