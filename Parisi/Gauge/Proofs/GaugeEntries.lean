module
public import Parisi.Gauge.Statements.Curvature
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Parisi.Gauge.Proofs

private theorem coordDeriv_eq_fderiv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Differentiable ℝ f)
    (y : Fin n → ℝ) (i : Fin n) :
    SpinGlass.Internal.coordinateDerivative f y i = fderiv ℝ f y (Pi.single i 1) := by
  have hl : HasFDerivAt f (fderiv ℝ f y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact (hf y).hasFDerivAt
  have h : HasDerivAt (fun a => f (Function.update y i a))
      (fderiv ℝ f y (Pi.single i 1)) (y i) :=
    hl.comp_hasDerivAt_of_eq (y i) (hasDerivAt_update y i (y i)) rfl
  exact h.deriv

private theorem coordHessian_eq_fderiv_fderiv {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (x : Fin n → ℝ) (i j : Fin n) :
    SpinGlass.Internal.coordinateHessian f x i j =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) := hfd.differentiable (by norm_num)
  have hg : (fun y => SpinGlass.Internal.coordinateDerivative f y i) =
      fun y => fderiv ℝ f y (Pi.single i 1) :=
    funext fun y => coordDeriv_eq_fderiv f hd1 y i
  have hgdiff : Differentiable ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) :=
    hd2.clm_apply (differentiable_const _)
  have hH : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single i 1))
      ((fderiv ℝ f x).comp (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) +
        (fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i 1)) x :=
    (hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1) x)
  show SpinGlass.Internal.coordinateDerivative
      (fun y => SpinGlass.Internal.coordinateDerivative f y i) x j = _
  rw [hg, coordDeriv_eq_fderiv _ hgdiff x j, hH.fderiv]
  simp

public theorem GaugeEntries : Parisi.GaugeEntriesStatement := by
  unfold Parisi.GaugeEntriesStatement
  intro n f hf x i j
  exact coordHessian_eq_fderiv_fderiv f hf x i j

end Parisi.Gauge.Proofs
