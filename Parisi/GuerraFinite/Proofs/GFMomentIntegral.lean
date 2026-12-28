module
public import Parisi.GuerraFinite.Statements.Corrections

namespace Parisi.GuerraFinite.Proofs

open MeasureTheory

private lemma integrable_sq_unitQ (ν : Parisi.OrderLaw) :
    Integrable (fun x : Parisi.UnitQ => x.val ^ 2) ν.toMeasure := by
  refine Integrable.of_bound (C := 1) ?_ ?_
  · exact (by fun_prop : Continuous fun x : Parisi.UnitQ => x.val ^ 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    have h0 : (0 : ℝ) ≤ x.val := x.2.1
    have h1 : x.val ≤ 1 := x.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith

public theorem GFMomentIntegral : Parisi.GFMomentIntegralStatement := by
  intro p ν a
  have hsq : Integrable (fun x : Parisi.UnitQ => x.val ^ 2) ν.toMeasure :=
    integrable_sq_unitQ ν
  have h1 : Integrable (fun _ : Parisi.UnitQ => a) ν.toMeasure := integrable_const a
  have h2 : Integrable (fun x : Parisi.UnitQ => p.t * x.val ^ 2 / 2) ν.toMeasure :=
    (hsq.const_mul p.t).div_const 2
  rw [integral_sub h1 h2, integral_div, integral_const_mul]
  simp [Parisi.moment]

end Parisi.GuerraFinite.Proofs
