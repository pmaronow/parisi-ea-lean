module
public import Parisi.FiniteRecursion.Statements.Evaluation

namespace Parisi.FiniteRecursion.Proofs

open MeasureTheory Parisi.Cascade

theorem exp_terminal_split (u x : ℝ) :
    Real.exp (terminal (u + x)) =
      Real.exp u * Real.exp x + Real.exp (-u) * Real.exp (-x) := by
  have hpos : (0 : ℝ) < 2 * Real.cosh (u + x) := by
    have := Real.cosh_pos (u + x)
    linarith
  unfold terminal
  rw [Real.exp_log hpos, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
  ring

theorem exp_offer_split {r : ℕ} (d : Fin r → ℝ) (u : ℝ) (y : Fin r → ℝ) :
    Real.exp (Parisi.FiniteRecursion.offer d u y) =
      Real.exp u * Real.exp (Parisi.FiniteRecursion.tilt d 1 y) +
        Real.exp (-u) * Real.exp (Parisi.FiniteRecursion.tilt d (-1) y) := by
  unfold Parisi.FiniteRecursion.offer Parisi.FiniteRecursion.tilt
  rw [one_mul, neg_one_mul]
  exact exp_terminal_split u (Parisi.FiniteRecursion.linear d y)

public theorem MassSplit : Parisi.FiniteRecursion.MassSplitStatement := by
  unfold Parisi.FiniteRecursion.MassSplitStatement
  intro r d u wz h1 h2
  have hi1 : Integrable (fun α => Real.exp (Parisi.FiniteRecursion.tilt d 1 (pathMarks α wz.2)))
      wz.1.toMeasure := h1.1
  have hi2 : Integrable (fun α => Real.exp (Parisi.FiniteRecursion.tilt d (-1) (pathMarks α wz.2)))
      wz.1.toMeasure := h2.1
  have hfun : (fun α => Real.exp (Parisi.FiniteRecursion.offer d u (pathMarks α wz.2))) =
      fun α => Real.exp u * Real.exp (Parisi.FiniteRecursion.tilt d 1 (pathMarks α wz.2)) +
        Real.exp (-u) * Real.exp (Parisi.FiniteRecursion.tilt d (-1) (pathMarks α wz.2)) :=
    funext fun α => exp_offer_split d u (pathMarks α wz.2)
  show (∫ α, Real.exp (Parisi.FiniteRecursion.offer d u (pathMarks α wz.2)) ∂wz.1.toMeasure) =
      Real.exp u * (∫ α, Real.exp (Parisi.FiniteRecursion.tilt d 1 (pathMarks α wz.2))
        ∂wz.1.toMeasure) +
      Real.exp (-u) * (∫ α, Real.exp (Parisi.FiniteRecursion.tilt d (-1) (pathMarks α wz.2))
        ∂wz.1.toMeasure)
  rw [hfun, integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
    integral_const_mul]

end Parisi.FiniteRecursion.Proofs
