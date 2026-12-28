module
public import Parisi.Gauge.Statements.Curvature

namespace Parisi.Gauge.Proofs

open Parisi.Local

private theorem gaugeLine_path_contDiff {I : Type} [Fintype I] (z w : I → ℝ) :
    ContDiff ℝ 2 (fun r : ℝ => z + r • w) := by
  fun_prop

private theorem gaugeLine_path_hasDerivAt {I : Type} [Fintype I] (z w : I → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => z + r • w) w r := by
  simpa using ((hasDerivAt_id r).smul_const w).const_add z

private theorem gaugeLine_first_hasDerivAt {I : Type} [Fintype I] (f : (I → ℝ) → ℝ)
    (hd : Differentiable ℝ f) (z w : I → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => f (z + r • w)) (fderiv ℝ f (z + r • w) w) r :=
  (hd (z + r • w)).hasFDerivAt.comp_hasDerivAt r (gaugeLine_path_hasDerivAt z w r)

private theorem gaugeLine_second_hasDerivAt {I : Type} [Fintype I] (f : (I → ℝ) → ℝ)
    (hFd : Differentiable ℝ (fderiv ℝ f)) (z w : I → ℝ) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (z + r • w) w)
      (fderiv ℝ (fderiv ℝ f) z w w) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ f (z + r • w))
      (fderiv ℝ (fderiv ℝ f) (z + (0 : ℝ) • w) w) 0 :=
    (hFd (z + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 (gaugeLine_path_hasDerivAt z w 0)
  have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa using h2

private theorem gaugeLine_rule {I : Type} [Fintype I] (f : (I → ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (z w : I → ℝ) :
    deriv (deriv (fun r : ℝ => f (z + r • w))) 0 = secondDir f z w := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hFd : Differentiable ℝ (fderiv ℝ f) := hF.differentiable (by norm_num)
  have hderiv : deriv (fun r : ℝ => f (z + r • w)) = fun r => fderiv ℝ f (z + r • w) w := by
    funext r
    exact (gaugeLine_first_hasDerivAt f hd z w r).deriv
  rw [hderiv, (gaugeLine_second_hasDerivAt f hFd z w).deriv]
  rfl

public theorem GaugeLineRule : Parisi.GaugeLineRuleStatement := by
  intro I _ f hf z w
  refine ⟨?_, ?_⟩
  · exact hf.comp (gaugeLine_path_contDiff z w)
  · exact gaugeLine_rule f hf z w

end Parisi.Gauge.Proofs
