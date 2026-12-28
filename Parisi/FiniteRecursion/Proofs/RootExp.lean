module
public import Parisi.FiniteRecursion.Statements.Tail

namespace Parisi.FiniteRecursion.Proofs

variable {r : ℕ}

private theorem scaleError_split (d : Fin r → ℝ) (h s x : ℝ) :
    Parisi.FiniteRecursion.scaleError d (h + s * x) =
      Real.exp (-2 * h + 2 * ∑ i, d i) * Real.exp ((-2 * s) * x) := by
  unfold Parisi.FiniteRecursion.scaleError
  rw [← Real.exp_add]
  congr 1
  ring

private theorem exponent_le (t qL : ℝ) (ht : 0 < t) (hq : qL ≤ 1) :
    t * qL ≤ t := by
  nlinarith

public theorem RootExp : Parisi.FiniteRecursion.RootExpStatement := by
  unfold Parisi.FiniteRecursion.RootExpStatement
  intro hN hG p r q hq h
  obtain ⟨h0, _, _, hsum⟩ := hG p r q hq
  have hsq : Real.sqrt (Parisi.FiniteRecursion.rootVar p q) ^ 2 =
      Parisi.FiniteRecursion.rootVar p q := Real.sq_sqrt h0
  have hfun : ∀ x : ℝ, Parisi.FiniteRecursion.scaleError (Parisi.FiniteRecursion.gaps p q)
      (Parisi.FiniteRecursion.shifted p q h x) =
        Real.exp (-2 * h + 2 * ∑ i, Parisi.FiniteRecursion.gaps p q i) *
          Real.exp ((-2 * Real.sqrt (Parisi.FiniteRecursion.rootVar p q)) * x) :=
    fun x => scaleError_split _ h _ x
  obtain ⟨hint, hval, _⟩ := hN (-2 * Real.sqrt (Parisi.FiniteRecursion.rootVar p q))
  simp only [hfun]
  refine ⟨hint.const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, hval]
  have hc : (-2 * Real.sqrt (Parisi.FiniteRecursion.rootVar p q)) ^ 2 / 2 =
      2 * Parisi.FiniteRecursion.rootVar p q := by
    rw [show (-2 * Real.sqrt (Parisi.FiniteRecursion.rootVar p q)) ^ 2 / 2 =
        2 * Real.sqrt (Parisi.FiniteRecursion.rootVar p q) ^ 2 by ring, hsq]
  rw [hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hqle : (q (Fin.last r)).val ≤ 1 := (q (Fin.last r)).property.2
  have hbound : p.t * (q (Fin.last r)).val ≤ p.t := exponent_le p.t _ p.ht hqle
  unfold Parisi.FiniteRecursion.rootVar at *
  rw [hsum]
  nlinarith

end Parisi.FiniteRecursion.Proofs
