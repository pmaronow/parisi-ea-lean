module
public import Parisi.AuxPath.Statements.Levels

open scoped ContDiff
open Parisi.Spatial

namespace Parisi.AuxPath.Proofs

private lemma hasDerivAt_line {d : Dim} {L : Side} (x v : Vec d L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • v) v t := by
  have h := ((hasDerivAt_id t).smul_const v).const_add x
  simpa using h

private lemma hasDerivAt_comp_line {d : Dim} {L : Side} (f : Vec d L → ℝ)
    (hf : ContDiff ℝ ∞ f) (x v : Vec d L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hd : DifferentiableAt ℝ f (x + t • v) :=
    (hf.differentiable (by simp)).differentiableAt
  exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x v t)

private lemma hasDerivAt_fderiv_comp_line {d : Dim} {L : Side} (f : Vec d L → ℝ)
    (hf : ContDiff ℝ ∞ f) (x v : Vec d L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hFd : DifferentiableAt ℝ (fderiv ℝ f) (x + t • v) :=
    (hF.differentiable (by simp)).differentiableAt
  have hc : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    hFd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x v t)
  have h := hc.clm_apply (hasDerivAt_const t v)
  simpa using h

public theorem auxPathLine : Parisi.auxPathLineStatement := by
  intro d L f hf x v
  dsimp only
  refine ⟨?_, ?_⟩
  · have h := hasDerivAt_comp_line f hf x v 0
    rw [zero_smul, add_zero] at h
    exact h.deriv
  · have hfun : deriv (fun s : ℝ => f (x + s • v))
        = fun t => fderiv ℝ f (x + t • v) v :=
      funext fun t => (hasDerivAt_comp_line f hf x v t).deriv
    rw [hfun]
    have h := hasDerivAt_fderiv_comp_line f hf x v 0
    rw [zero_smul, add_zero] at h
    exact h.deriv

end Parisi.AuxPath.Proofs
