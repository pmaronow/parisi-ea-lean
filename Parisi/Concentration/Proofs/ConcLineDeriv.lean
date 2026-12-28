module
public import Parisi.Concentration.Statements.Density

namespace Parisi.Concentration.Proofs

open scoped ContDiff

private theorem clLine_hasDerivAt {I : Type} [Fintype I] (x w : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • w) w t := by
  simpa using ((hasDerivAt_id t).smul_const w).const_add x

private theorem clFirst_hasDerivAt {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hd : Differentiable ℝ U) (x w : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U (x + s • w)) (fderiv ℝ U (x + t • w) w) t :=
  ((hd (x + t • w)).hasFDerivAt).comp_hasDerivAt t (clLine_hasDerivAt x w t)

private theorem clSecond_hasDerivAt {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (x w : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ U (x + s • w) w)
      (Parisi.Local.secondDir U (x + t • w) w) t := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ U) := (contDiff_infty_iff_fderiv.mp hU).2
  have hFd : Differentiable ℝ (fderiv ℝ U) := (contDiff_infty_iff_fderiv.mp hF).1
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ U (x + s • w))
      (fderiv ℝ (fderiv ℝ U) (x + t • w) w) t :=
    (hFd (x + t • w)).hasFDerivAt.comp_hasDerivAt t (clLine_hasDerivAt x w t)
  have h2 := h1.clm_apply (hasDerivAt_const t w)
  simpa [Parisi.Local.secondDir] using h2

public theorem ConcLineDeriv : Parisi.ConcLineDerivStatement := by
  intro I _ U hU x w t
  have hd : Differentiable ℝ U := (contDiff_infty_iff_fderiv.mp hU).1
  exact ⟨clFirst_hasDerivAt U hd x w t, clSecond_hasDerivAt U hU x w t⟩

end Parisi.Concentration.Proofs
