module
public import Parisi.Replicas.Statements.Observables
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.GroupWithZero

namespace Parisi.Replicas.Proofs

private theorem continuous_sign_eval {V : Type} (i : ℕ) (x : V) :
    Continuous (fun σ : ℕ → Parisi.Spin V => Parisi.sign (σ i x)) :=
  (continuous_of_discreteTopology : Continuous Parisi.sign).comp
    ((continuous_apply x).comp (continuous_apply i))

private theorem continuous_window_sum {V : Type} (A : Parisi.Window V) (i j : ℕ) :
    Continuous (fun σ : ℕ → Parisi.Spin V =>
      ∑ x ∈ A.val, Parisi.sign (σ i x) * Parisi.sign (σ j x)) :=
  continuous_finsetSum _ fun x _ => (continuous_sign_eval i x).mul (continuous_sign_eval j x)

public theorem RepWindowContinuous : Parisi.RepWindowContinuousStatement := by
  intro V A
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hdiv : Continuous (fun σ : ℕ → Parisi.Spin V =>
      (∑ x ∈ A.val, Parisi.sign (σ i x) * Parisi.sign (σ j x)) / (A.val.card : ℝ)) :=
    (continuous_window_sum A i j).div_const _
  exact continuous_projIcc.comp hdiv

end Parisi.Replicas.Proofs
