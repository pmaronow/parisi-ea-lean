module
public import Parisi.PinLikelihood.Statements.Moments

namespace Parisi.PinLikelihood.Proofs

private lemma pl_pow_prod_finset {V : Type} [DecidableEq V] (u : V → ℝ)
    (hu : ∀ y, 0 ≤ u y) (q : ℝ) (s : Finset V) :
    (∏ y ∈ s, u y) ^ q = ∏ y ∈ s, u y ^ q := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hu a) (Finset.prod_nonneg fun y _ => hu y), ih]

public theorem plPowerProduct : Parisi.plPowerProductStatement := by
  classical
  intro V _ u hu q
  show (∏ y, u y) ^ q = ∏ y, u y ^ q
  exact pl_pow_prod_finset u hu q Finset.univ

end Parisi.PinLikelihood.Proofs
