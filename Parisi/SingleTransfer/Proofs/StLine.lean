module
public import Parisi.SingleTransfer.Statements.Variance

namespace Parisi.SingleTransfer.Proofs

open scoped ContDiff

private theorem stLine_affine_hasDerivAt {I : Type} [Fintype I] (x v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

private theorem stLine_first_hasDerivAt {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (x v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U (x + s • v)) (fderiv ℝ U (x + t • v) v) t := by
  have hd : Differentiable ℝ U := (contDiff_infty_iff_fderiv.mp hU).1
  exact ((hd (x + t • v)).hasFDerivAt).comp_hasDerivAt t (stLine_affine_hasDerivAt x v t)

private theorem stLine_deriv_eq {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (x v : I → ℝ) :
    deriv (fun s : ℝ => U (x + s • v)) = fun t => fderiv ℝ U (x + t • v) v := by
  funext t
  exact (stLine_first_hasDerivAt U hU x v t).deriv

private theorem stLine_second_hasDerivAt {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (x v : I → ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ U (x + s • v) v)
      (fderiv ℝ (fderiv ℝ U) x v v) 0 := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ U) := (contDiff_infty_iff_fderiv.mp hU).2
  have hFd : Differentiable ℝ (fderiv ℝ U) := (contDiff_infty_iff_fderiv.mp hF).1
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ U (x + s • v))
      (fderiv ℝ (fderiv ℝ U) (x + (0 : ℝ) • v) v) 0 :=
    (hFd (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (stLine_affine_hasDerivAt x v 0)
  have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa using h2

public theorem StLine : Parisi.StLineStatement := by
  intro I _ U hU x v
  rw [stLine_deriv_eq U hU x v, (stLine_second_hasDerivAt U hU x v).deriv]
  rfl

end Parisi.SingleTransfer.Proofs
