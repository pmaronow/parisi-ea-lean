module
public import Parisi.Brascamp.Statements.Moments

namespace Parisi.Brascamp.Proofs

open Parisi.Local
open scoped ContDiff

private theorem bl_path_hasDerivAt {I : Type} [Fintype I] (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • x) x t := by
  simpa using (hasDerivAt_id t).smul_const x

private theorem bl_U_path {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : Differentiable ℝ U) (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => U (s • x)) (fderiv ℝ U (t • x) x) t :=
  (hU (t • x)).hasFDerivAt.comp_hasDerivAt t (bl_path_hasDerivAt x t)

private theorem bl_grad_path {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (x : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ U (s • x) x) (secondDir U (t • x) x) t := by
  have hg : Differentiable ℝ (fderiv ℝ U) :=
    ((contDiff_infty_iff_fderiv.1 hU).2).differentiable (by simp)
  have h1 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (t • x)) (t • x) :=
    (hg (t • x)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt t (bl_path_hasDerivAt x t)
  have h3 := h2.clm_apply (hasDerivAt_const t x)
  convert h3 using 1
  all_goals simp [secondDir]

private theorem bl_D_path {I : Type} [Fintype I] (U : (I → ℝ) → ℝ)
    (hU : ContDiff ℝ ∞ U) (x : I → ℝ) (c : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ U (s • x) x - c * sqNorm x * s)
      (secondDir U (t • x) x - c * sqNorm x) t := by
  have h := (bl_grad_path U hU x t).sub ((hasDerivAt_id' t).const_mul (c * sqNorm x))
  convert h using 1
  ring

public theorem blTangent : Parisi.blTangentStatement := by
  unfold Parisi.blTangentStatement
  intro I _ U c hU hcurv x
  have hdiff : Differentiable ℝ U := (contDiff_infty_iff_fderiv.1 hU).1

  have hmono : Monotone (fun s : ℝ => fderiv ℝ U (s • x) x - c * sqNorm x * s) :=
    monotone_of_hasDerivAt_nonneg
      (f' := fun t => secondDir U (t • x) x - c * sqNorm x)
      (fun t => bl_D_path U hU x c t)
      (fun t => sub_nonneg.2 (hcurv (t • x) x))

  have hA : ∀ t : ℝ, HasDerivAt
      (fun s : ℝ => U (s • x) - c * sqNorm x / 2 * s ^ 2)
      (fderiv ℝ U (t • x) x - c * sqNorm x * t) t := by
    intro t
    have h := (bl_U_path U hdiff x t).sub
      ((hasDerivAt_pow 2 t).const_mul (c * sqNorm x / 2))
    convert h using 1
    norm_num
    ring
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
    (fun s : ℝ => U (s • x) - c * sqNorm x / 2 * s ^ 2)
    (fun t : ℝ => fderiv ℝ U (t • x) x - c * sqNorm x * t)
    zero_lt_one
    (fun t _ => (hA t).continuousAt.continuousWithinAt)
    (fun t _ => hA t)
  have hm : fderiv ℝ U 0 x - c * sqNorm x * 0 ≤
      fderiv ℝ U (ξ • x) x - c * sqNorm x * ξ := by
    have := hmono hξ.1.le
    simpa using this
  have hξ' : fderiv ℝ U (ξ • x) x - c * sqNorm x * ξ =
      (U x - c * sqNorm x / 2 * 1 ^ 2 - (U 0 - c * sqNorm x / 2 * 0 ^ 2)) / (1 - 0) := by
    have := hξeq
    simpa using this
  have hR : (U x - c * sqNorm x / 2 * 1 ^ 2 - (U 0 - c * sqNorm x / 2 * 0 ^ 2)) / (1 - 0)
      = U x - U 0 - c * sqNorm x / 2 := by
    ring
  linarith [hm, hξ', hR]

end Parisi.Brascamp.Proofs
