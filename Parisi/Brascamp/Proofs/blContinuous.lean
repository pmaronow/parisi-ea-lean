module
public import Parisi.Brascamp.Statements.Energy
public import Mathlib.Topology.Instances.Matrix

namespace Parisi.Brascamp.Proofs

public theorem blContinuous : Parisi.blContinuousStatement := by
  intro I _ _ n e U f hU hf hfD hHess hPD

  have hDf : Continuous (fderiv ℝ f) := (contDiff_infty_iff_fderiv.1 hf).2.continuous
  have hU1 := (contDiff_infty_iff_fderiv.1 hU).2
  have hDU : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    (contDiff_infty_iff_fderiv.1 hU1).2.continuous
  have hφ : Continuous (Parisi.blCoords e) := (Parisi.blCoords e).continuous

  have hGrad : Continuous fun y : Fin n → ℝ =>
      SpinGlass.Internal.coordinateDerivative (f ∘ Parisi.blCoords e) y := by
    refine continuous_pi fun i => ?_
    refine Continuous.congr (f := fun y : Fin n → ℝ =>
      fderiv ℝ f (Parisi.blCoords e y) (Pi.single (e i) 1)) ?_ (fun y => (hfD y i).symm)
    exact (hDf.comp hφ).clm_apply continuous_const

  have hHessC : Continuous fun y : Fin n → ℝ =>
      SpinGlass.Internal.coordinateHessian (U ∘ Parisi.blCoords e) y := by
    refine continuous_matrix fun i j => ?_
    refine Continuous.congr (f := fun y : Fin n → ℝ =>
      fderiv ℝ (fderiv ℝ U) (Parisi.blCoords e y) (Pi.single (e j) 1) (Pi.single (e i) 1))
      ?_ (fun y => (hHess y i j).symm)
    exact ((hDU.comp hφ).clm_apply continuous_const).clm_apply continuous_const

  have hInv : Continuous fun y : Fin n → ℝ =>
      (SpinGlass.Internal.coordinateHessian (U ∘ Parisi.blCoords e) y)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    have hdet : 0 < (SpinGlass.Internal.coordinateHessian (U ∘ Parisi.blCoords e) y).det :=
      Matrix.PosDef.det_pos (hPD y)
    have hring : ContinuousAt Ring.inverse
        (SpinGlass.Internal.coordinateHessian (U ∘ Parisi.blCoords e) y).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne'
    exact (continuousAt_matrix_inv _ hring).comp hHessC.continuousAt

  show Continuous fun y : Fin n → ℝ =>
    dotProduct (SpinGlass.Internal.coordinateDerivative (f ∘ Parisi.blCoords e) y)
      (Matrix.mulVec
        ((SpinGlass.Internal.coordinateHessian (U ∘ Parisi.blCoords e) y)⁻¹)
        (SpinGlass.Internal.coordinateDerivative (f ∘ Parisi.blCoords e) y))
  exact hGrad.dotProduct (hInv.matrix_mulVec hGrad)

end Parisi.Brascamp.Proofs
