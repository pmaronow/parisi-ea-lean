module
public import Parisi.ScalarSmoothing.Statements.Kernel

open MeasureTheory

namespace Parisi.ScalarSmoothing.Proofs

private theorem smooth_eq_branch (θ s : ℝ) (hθ : 0 ≤ θ)
    (hB : Parisi.ScalarSmoothing.BranchStatement) (f : ℝ → ℝ) :
    Parisi.smooth θ s f = fun x : ℝ =>
      if 0 < θ then θ⁻¹ * Real.log (∫ z, Real.exp (θ * f (x + Real.sqrt s * z)) ∂Parisi.standard)
      else ∫ z, f (x + Real.sqrt s * z) ∂Parisi.standard := by
  funext x
  have h := hB θ hθ (∫ z, f (x + Real.sqrt s * z) ∂Parisi.standard)
    (Real.log (∫ z, Real.exp (θ * f (x + Real.sqrt s * z)) ∂Parisi.standard))
  unfold Parisi.smooth
  exact h

public theorem LipAdapter : Parisi.ScalarSmoothing.LipAdapterStatement := by
  unfold Parisi.ScalarSmoothing.LipAdapterStatement Parisi.ScalarSmoothing.UnitLipStatement
  intro hB θ hθ s _hs f hf
  have hθ0 : 0 ≤ θ := (Set.mem_Icc.mp hθ).1
  rw [smooth_eq_branch θ s hθ0 hB f]
  exact SpinGlass.lipschitzWith_one_gaussianGridStep hf θ (Real.sqrt s)

end Parisi.ScalarSmoothing.Proofs
