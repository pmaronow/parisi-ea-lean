module
public import Parisi.FiniteRecursion.Statements.Mark
import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGridLipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Parisi.FiniteRecursion.Proofs

private theorem terminal_lipschitz :
    LipschitzWith 1 Parisi.Cascade.terminal :=
  SpinGlass.lipschitzWith_one_log_two_cosh

private theorem terminal_zero :
    Parisi.Cascade.terminal 0 = Real.log 2 := by
  show Real.log (2 * Real.cosh 0) = Real.log 2
  rw [Real.cosh_zero, mul_one]

private theorem terminal_nonneg (u : ℝ) :
    0 ≤ Parisi.Cascade.terminal u := by
  show 0 ≤ Real.log (2 * Real.cosh u)
  apply Real.log_nonneg
  have h1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
  linarith

private theorem terminal_sub_le (u : ℝ) :
    Parisi.Cascade.terminal u - Parisi.Cascade.terminal 0 ≤ |u - 0| := by
  have h := terminal_lipschitz.dist_le_mul u 0
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact (le_abs_self _).trans h

public theorem TerminalBound : Parisi.FiniteRecursion.TerminalBoundStatement := by
  unfold Parisi.FiniteRecursion.TerminalBoundStatement
  refine ⟨terminal_lipschitz, fun u => ⟨terminal_nonneg u, ?_⟩⟩
  have h := terminal_sub_le u
  rw [terminal_zero] at h
  simp only [sub_zero] at h
  linarith

end Parisi.FiniteRecursion.Proofs
