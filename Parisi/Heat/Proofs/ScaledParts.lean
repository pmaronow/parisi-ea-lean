module
public import Parisi.Heat.Statements.Scalar
public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Parisi.Heat.Proofs

open MeasureTheory

private theorem hasDerivAt_scaled_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (t z : ℝ) :
    HasDerivAt (fun w : ℝ => deriv g (t * w)) (deriv (deriv g) (t * z) * t) z := by
  have hd : HasDerivAt (deriv g) (deriv (deriv g) (t * z)) (t * z) :=
    (hg.differentiable_deriv_two (t * z)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℝ => t * w) t z := by
    simpa using (hasDerivAt_id' z).const_mul t
  exact hd.comp z hlin

public theorem ScaledParts : Parisi.Heat.ScaledPartsStatement := by
  unfold Parisi.Heat.ScaledPartsStatement
  intro g t hg hi0 hi1 hi2
  have hpt : ∀ x : ℝ, deriv (fun w : ℝ => deriv g (t * w)) x = deriv (deriv g) (t * x) * t :=
    fun x => (hasDerivAt_scaled_deriv hg t x).deriv
  have hdiff : Differentiable ℝ (fun w : ℝ => deriv g (t * w)) :=
    fun x => (hasDerivAt_scaled_deriv hg t x).differentiableAt
  have hderiv_int :
      Integrable (deriv (fun w : ℝ => deriv g (t * w))) SpinGlass.standardNormal := by
    have hfun : deriv (fun w : ℝ => deriv g (t * w)) =
        fun x => deriv (deriv g) (t * x) * t := funext hpt
    rw [hfun]
    exact hi2.mul_const t
  have hibp := SpinGlass.standardNormal_integral_mul_eq_integral_deriv hdiff hi0 hi1 hderiv_int
  simp only [hpt] at hibp
  rw [integral_mul_const] at hibp
  unfold Parisi.Heat.amp
  show (∫ z, z * deriv g (t * z) ∂SpinGlass.standardNormal) =
    t * ∫ z, deriv (deriv g) (t * z) ∂SpinGlass.standardNormal
  rw [hibp]
  exact mul_comm _ _

end Parisi.Heat.Proofs
