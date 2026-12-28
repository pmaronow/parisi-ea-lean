module
public import Parisi.RetentionIdentity.Statements.Addition

namespace Parisi.RetentionIdentity.Proofs

private theorem factor_hasDerivAt {V : Type} [DecidableEq V] (s : Finset V) (a : ℝ) (i : V) :
    HasDerivAt (fun x : ℝ => if i ∈ s then x else 1 - x) (if i ∈ s then (1 : ℝ) else -1) a := by
  by_cases h : i ∈ s
  · simp only [h, ↓reduceIte]
    exact hasDerivAt_id' a
  · simp only [h, ↓reduceIte]
    exact (hasDerivAt_id' a).const_sub 1

public theorem riProductRule : Parisi.riProductRuleStatement := by
  unfold Parisi.riProductRuleStatement Parisi.riMassDerivStatement
  intro hprod V _ _ a s
  have hfun : (fun x : ℝ => Parisi.Local.bernoulliMass x s) =
      fun y : ℝ => ∏ i : V, if i ∈ s then y else 1 - y :=
    funext fun x => hprod V x s
  have key : HasDerivAt (fun y : ℝ => ∏ i ∈ (Finset.univ : Finset V), if i ∈ s then y else 1 - y)
      (∑ i ∈ (Finset.univ : Finset V),
        (∏ j ∈ Finset.univ.erase i, if j ∈ s then a else 1 - a) • (if i ∈ s then (1 : ℝ) else -1)) a :=
    HasDerivAt.fun_finsetProd fun i _ => factor_hasDerivAt s a i
  rw [hfun]
  refine key.congr_deriv ?_
  unfold Parisi.riSlope Parisi.riOmit
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]

end Parisi.RetentionIdentity.Proofs
