module
public import Parisi.Stability.Statements.Probe
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Parisi.Stability.Proofs

private theorem mean_hasDerivAt_site {V : Type} [Fintype V] (f : V → ℝ → ℝ)
    (hf : ∀ i, Differentiable ℝ (f i)) (x : ℝ) :
    HasDerivAt (fun y => Parisi.mean (fun i => f i y))
      (Parisi.mean (fun i => deriv (f i) x)) x := by
  unfold Parisi.mean
  exact (HasDerivAt.fun_sum (fun i _ => (hf i x).hasDerivAt)).div_const _

public theorem stabilityMeanDerivative : Parisi.stabilityMeanDerivativeStatement := by
  intro V _ _ f hf
  refine ⟨fun x => (mean_hasDerivAt_site f hf x).differentiableAt, ?_⟩
  funext x
  exact (mean_hasDerivAt_site f hf x).deriv

end Parisi.Stability.Proofs
