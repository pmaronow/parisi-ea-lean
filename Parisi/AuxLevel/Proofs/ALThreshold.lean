module
public import Parisi.AuxLevel.Statements.Scale

namespace Parisi.AuxLevel.Proofs

open Filter

public theorem ALThreshold : Parisi.ALThresholdStatement := by
  unfold Parisi.ALThresholdStatement
  rw [Filter.eventually_atTop]
  refine ⟨⟨⌈Real.exp 20⌉₊ + 1, Nat.succ_pos _⟩, fun d hd => ?_⟩
  have hd1 : ⌈Real.exp 20⌉₊ + 1 ≤ (d : ℕ) := hd
  have hd2 : ⌈Real.exp 20⌉₊ ≤ (d : ℕ) := by omega
  have hd3 : (⌈Real.exp 20⌉₊ : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd2
  have h1 : Real.exp 20 ≤ ((d : ℕ) : ℝ) := (Nat.le_ceil _).trans hd3
  calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
    _ ≤ Real.log ((d : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 20) h1

end Parisi.AuxLevel.Proofs
