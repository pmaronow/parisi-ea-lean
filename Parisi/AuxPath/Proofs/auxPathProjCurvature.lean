module
public import Parisi.AuxPath.Statements.Project

open scoped ContDiff

namespace Parisi.AuxPath.Proofs

private theorem line_second_deriv {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (z w : I → ℝ) :
    deriv (deriv (fun t : ℝ => U (z + t • w))) 0 = fderiv ℝ (fderiv ℝ U) z w w := by
  have hD : Differentiable ℝ U := (contDiff_infty_iff_fderiv.1 hU).1
  have hF : ContDiff ℝ ∞ (fderiv ℝ U) := (contDiff_infty_iff_fderiv.1 hU).2
  have hFd : Differentiable ℝ (fderiv ℝ U) := hF.differentiable (by simp)
  have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • w) w s := by
    intro s
    have h := ((hasDerivAt_id s).smul_const w).const_add z
    simpa using h
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => U (z + t • w)) (fderiv ℝ U (z + s • w) w) s :=
    fun s => ((hD (z + s • w)).hasFDerivAt).comp_hasDerivAt s (hγ s)
  have hdg : deriv (fun t : ℝ => U (z + t • w)) =
      fun s : ℝ => fderiv ℝ U (z + s • w) w :=
    funext fun s => (h1 s).deriv
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ U (z + s • w))
      (fderiv ℝ (fderiv ℝ U) (z + s • w) w) s :=
    fun s => ((hFd (z + s • w)).hasFDerivAt).comp_hasDerivAt s (hγ s)
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ U (z + s • w) w)
      (fderiv ℝ (fderiv ℝ U) (z + (0 : ℝ) • w) w w + fderiv ℝ U (z + (0 : ℝ) • w) 0) 0 :=
    (h2 0).clm_apply (hasDerivAt_const (0 : ℝ) w)
  rw [hdg, h3.deriv]
  simp

public theorem auxPathProjCurvature : Parisi.auxPathProjCurvatureStatement := by
  intro I _ U hU hpos z
  unfold Parisi.Local.curvature Parisi.Local.secondDir Parisi.Local.sqNorm
  intro w
  have h := hpos z w
  rw [line_second_deriv U hU z w] at h
  rw [one_mul]
  exact h

end Parisi.AuxPath.Proofs
