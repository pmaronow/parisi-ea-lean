module
public import Parisi.PoissonArrival.Statements.Laplace

namespace Parisi.PoissonArrival.Proofs

open scoped ENNReal

private lemma expMinus_eq_ofReal_negExp (s : ℝ≥0∞) :
    Parisi.Cascade.expMinus s = ENNReal.ofReal (OAI.IsingPerceptron.negExp s) := by
  by_cases hs : s = ∞
  · subst hs
    rw [OAI.IsingPerceptron.negExp_top, ENNReal.ofReal_zero]
    unfold Parisi.Cascade.expMinus
    simp
  · have h := OAI.IsingPerceptron.negExp_ofReal (ENNReal.toReal_nonneg : 0 ≤ s.toReal)
    rw [ENNReal.ofReal_toReal hs] at h
    unfold Parisi.Cascade.expMinus
    simp [hs, h]

public theorem ExpMinus : Parisi.PoissonArrival.ExpMinusStatement := by
  unfold Parisi.PoissonArrival.ExpMinusStatement
  refine ⟨?_, fun s => expMinus_eq_ofReal_negExp s⟩
  have hfun : Parisi.Cascade.expMinus =
      fun s => ENNReal.ofReal (OAI.IsingPerceptron.negExp s) :=
    funext expMinus_eq_ofReal_negExp
  rw [hfun]
  exact OAI.IsingPerceptron.continuous_negExp.measurable.ennreal_ofReal

end Parisi.PoissonArrival.Proofs
