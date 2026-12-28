module
public import Parisi.RetentionIdentity.Statements.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Parisi.RetentionIdentity.Proofs

private lemma riEll_lower (h : ℝ) : Real.log 2 ≤ Real.log (2 * Real.cosh h) := by
  have h1 : (1 : ℝ) ≤ Real.cosh h := Real.one_le_cosh h
  exact Real.log_le_log (by norm_num) (by linarith)

private lemma riEll_upper (h : ℝ) :
    Real.log (2 * Real.cosh h) ≤ Real.log 2 + h ^ 2 / 2 := by
  have h2 : Real.cosh h ≤ Real.exp (h ^ 2 / 2) := Real.cosh_le_exp_half_sq h
  have hpos : (0 : ℝ) < 2 * Real.cosh h := by
    have : (0 : ℝ) < Real.cosh h := Real.cosh_pos h
    linarith
  have hle : 2 * Real.cosh h ≤ 2 * Real.exp (h ^ 2 / 2) := by linarith
  calc Real.log (2 * Real.cosh h)
      ≤ Real.log (2 * Real.exp (h ^ 2 / 2)) := Real.log_le_log hpos hle
    _ = Real.log 2 + Real.log (Real.exp (h ^ 2 / 2)) :=
        Real.log_mul (by norm_num) (Real.exp_pos _).ne'
    _ = Real.log 2 + h ^ 2 / 2 := by rw [Real.log_exp]

public theorem riEllBounds : Parisi.riEllBoundsStatement := by
  intro h
  unfold Parisi.riEll
  exact ⟨riEll_lower h, riEll_upper h⟩

end Parisi.RetentionIdentity.Proofs
