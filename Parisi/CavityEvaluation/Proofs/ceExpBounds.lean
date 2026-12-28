module
public import Parisi.CavityEvaluation.Statements.Fiber

namespace Parisi.CavityEvaluation.Proofs

private lemma exp_two_abs_le (y : ℝ) :
    Real.exp (2 * |y|) ≤ Real.exp (2 * y) + Real.exp (-2 * y) := by
  rcases abs_choice y with h | h
  · rw [h]
    have := Real.exp_pos (-2 * y)
    linarith
  · rw [h]
    have e : 2 * -y = -2 * y := by ring
    rw [e]
    have := Real.exp_pos (2 * y)
    linarith

private lemma exp_abs_sq (y : ℝ) : Real.exp |y| ^ 2 = Real.exp (2 * |y|) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private lemma exp_abs_le_exp_two_abs (y : ℝ) : Real.exp |y| ≤ Real.exp (2 * |y|) :=
  Real.exp_le_exp.mpr (by linarith [abs_nonneg y])

public theorem ceExpBounds : Parisi.ceExpBoundsStatement := by
  intro y
  have hE := exp_two_abs_le y
  refine ⟨?_, ?_⟩
  · exact (exp_abs_le_exp_two_abs y).trans hE
  · rw [exp_abs_sq]
    exact hE

end Parisi.CavityEvaluation.Proofs
