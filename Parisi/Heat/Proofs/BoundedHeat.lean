module
public import Parisi.Heat.Statements.Scalar
public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Parisi.Heat.Proofs

private theorem amp_sqrt_eq_scalarGaussianHeat (f : ℝ → ℝ) (v : ℝ) :
    Parisi.Heat.amp f (Real.sqrt v) = SpinGlass.scalarGaussianHeat f v 0 := by
  unfold Parisi.Heat.amp SpinGlass.scalarGaussianHeat
  simp only [zero_add]
  rfl

public theorem BoundedHeat : Parisi.Heat.BoundedHeatStatement := by
  unfold Parisi.Heat.BoundedHeatStatement
  intro g hg hb u hu
  obtain ⟨K, hK⟩ := hb
  have hf : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdf : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hd1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hddf : Continuous (deriv (deriv g)) := hd1.continuous_deriv_one
  have h₁ : ∀ y, |deriv g y| ≤ K := fun y => (hK y).1
  have h₂ : ∀ y, |deriv (deriv g) y| ≤ K := fun y => (hK y).2
  have hW := SpinGlass.hasDerivWithinAt_scalarGaussianHeat_variance hf hdf hddf h₁ h₂ 0 hu
  have e1 : (fun a => Parisi.Heat.amp g (Real.sqrt a)) =
      (fun a => SpinGlass.scalarGaussianHeat g a 0) :=
    funext fun a => amp_sqrt_eq_scalarGaussianHeat g a
  unfold Parisi.Heat.varDeriv
  rw [e1, amp_sqrt_eq_scalarGaussianHeat]
  exact hW

end Parisi.Heat.Proofs
