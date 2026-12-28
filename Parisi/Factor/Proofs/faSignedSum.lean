module
public import Parisi.Factor.Statements.Covariance

namespace Parisi.Factor.Proofs

open MeasureTheory

private theorem sign_faChoose_mul_eq_abs (x : ℝ) :
    Parisi.sign (Parisi.faChoose x) * x = |x| := by
  by_cases hx : 0 ≤ x
  · have hc : Parisi.faChoose x = true := decide_eq_true hx
    simp [Parisi.sign, hc, abs_of_nonneg hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    have hc : Parisi.faChoose x = false := decide_eq_false hx
    simp [Parisi.sign, hc, abs_of_neg hx']

public theorem faSignedSum : Parisi.faSignedSumStatement := by
  intro V Ω _ _ Q c h hh
  have hint : ∀ i : V,
      Integrable (fun ω => Parisi.sign (Parisi.faTheta c i) * h i ω) Q.toMeasure :=
    fun i => (hh i).1.const_mul _
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hint i), ?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul, ← (hh i).2]
  exact (sign_faChoose_mul_eq_abs (c i)).symm

end Parisi.Factor.Proofs
