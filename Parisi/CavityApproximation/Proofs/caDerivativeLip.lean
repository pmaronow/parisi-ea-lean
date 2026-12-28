module
public import Parisi.CavityApproximation.Statements.FiniteDerivative
public import Mathlib.Analysis.Calculus.MeanValue

namespace Parisi.CavityApproximation.Proofs

private lemma caDerivLip_regular (f g k : ℝ → ℝ)
    (hf : ∀ h, HasDerivAt f (g h) h) (hg : ∀ h, HasDerivAt g (k h) h)
    (hk : ∀ h, |k h| ≤ 1) (hgb : ∀ h, |g h| ≤ 1) :
    Parisi.caRegular f := by
  have hdf : deriv f = g := funext fun h => (hf h).deriv
  have hdg : deriv g = k := funext fun h => (hg h).deriv
  have hdiff : Differentiable ℝ f := fun h => (hf h).differentiableAt
  have hgdiff : Differentiable ℝ g := fun h => (hg h).differentiableAt
  unfold Parisi.caRegular
  refine ⟨hdiff, ?_, ?_⟩
  · intro h
    rw [hdf]
    exact hgb h
  · rw [hdf]
    apply lipschitzWith_of_nnnorm_deriv_le hgdiff
    intro x
    rw [hdg, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact hk x

public theorem caDerivativeLip : Parisi.caDerivativeLipStatement := by
  unfold Parisi.caDerivativeLipStatement
  intro f g k H
  have hf : ∀ h, HasDerivAt f (g h) h := fun h => (H h).1
  have hg : ∀ h, HasDerivAt g (k h) h := fun h => (H h).2.1
  have hgb : ∀ h, |g h| ≤ 1 := fun h => (H h).2.2.1
  have hk : ∀ h, |k h| ≤ 1 := fun h => (H h).2.2.2.2
  have hk0 : ∀ h, 0 ≤ k h := fun h => (H h).2.2.2.1
  have hdf : deriv f = g := funext fun h => (hf h).deriv
  have hdg : deriv g = k := funext fun h => (hg h).deriv
  refine ⟨caDerivLip_regular f g k hf hg hk hgb, fun h => ?_⟩
  rw [hdf, hdg]
  exact ⟨hk0 h, (abs_le.mp (hk h)).2⟩

end Parisi.CavityApproximation.Proofs
