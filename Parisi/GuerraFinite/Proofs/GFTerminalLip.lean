module
public import Parisi.GuerraFinite.Statements.Marks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

namespace Parisi.GuerraFinite.Proofs

private theorem terminal_hasDerivAt (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.log (2 * Real.cosh y)) (Real.tanh x) x := by
  have hc : HasDerivAt (fun y : ℝ => 2 * Real.cosh y) (2 * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).const_mul 2
  have hne : 2 * Real.cosh x ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.cosh_pos x).ne'
  refine (hc.log hne).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  exact mul_div_mul_left (Real.sinh x) (Real.cosh x) two_ne_zero

private theorem terminal_deriv_nnnorm_le (x : ℝ) :
    ‖deriv (fun y : ℝ => Real.log (2 * Real.cosh y)) x‖₊ ≤ 1 := by
  rw [(terminal_hasDerivAt x).deriv]
  have h1 : ‖Real.tanh x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (Real.abs_tanh_lt_one x).le
  exact_mod_cast h1

public theorem GFTerminalLip : Parisi.GFTerminalLipStatement := by
  unfold Parisi.GFTerminalLipStatement
  show LipschitzWith 1 (fun y : ℝ => Real.log (2 * Real.cosh y))
  exact lipschitzWith_of_nnnorm_deriv_le
    (fun x => (terminal_hasDerivAt x).differentiableAt) terminal_deriv_nnnorm_le

end Parisi.GuerraFinite.Proofs
