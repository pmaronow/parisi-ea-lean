module
public import Parisi.CavityApproximation.Statements.LimitDerivative
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace Parisi.CavityApproximation.Proofs

open Filter Topology

public theorem caIdentify : Parisi.caIdentifyStatement := by
  unfold Parisi.caIdentifyStatement
  intro f g d hreg hpt hunif
  have hev : ∀ᶠ n in atTop, ∀ x : ℝ, HasDerivAt (f n) (deriv (f n) x) x := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn x
    exact ((hreg n hn).1 x).hasDerivAt
  have hderiv : ∀ x : ℝ, HasDerivAt g (d x) x :=
    fun x => hasDerivAt_of_tendstoUniformly hunif hev hpt x
  have hdiff : Differentiable ℝ g := fun x => (hderiv x).differentiableAt
  exact ⟨hdiff, funext fun x => (hderiv x).deriv⟩

end Parisi.CavityApproximation.Proofs
