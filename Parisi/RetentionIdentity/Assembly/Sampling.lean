module
public import Parisi.RetentionIdentity.Statements.Sampling

@[expose] public section
namespace Parisi
open Local

theorem riMarkOne_of_independent (h : riIndependentStatement) (m : riMassOneStatement) :
    riMarkOneStatement := by
  intro V _ _ a ha i
  have e := h V a i (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one, m V a] at e
  unfold riMark
  rw [← Finset.sum_div, e, div_self ha.ne']

theorem riSampling_of_leaves (prod : riMassProductStatement) (mass : riMassOneStatement)
    (split : riPairSplitStatement) (fac : riFactorStepStatement)
    (pair : riPairExpectationStatement) (one : riMarkFirstStepStatement)
    (two : riMarkSecondStepStatement) (bias : riBiasStatement) (norm : riBiasOneStepStatement) :
    riSamplingStatement := by
  have factors := fac prod
  have indep := pair split factors
  have mark := riMarkOne_of_independent indep mass
  have first := one indep mark
  exact ⟨prod, split, factors, mark, first, two indep first, bias, norm bias mark⟩

end Parisi
