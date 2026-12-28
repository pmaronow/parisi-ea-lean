-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.GridData
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC014

open SpinGlass.BP.GRID0
open scoped Classical ContDiff

noncomputable section

variable {I : Type} [Fintype I]

theorem diff_of_contDiff {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (x : I → ℝ) :
    DifferentiableAt ℝ F x :=
  hF.differentiable (by simp) x

omit [Fintype I] in
theorem differentiableAt_update_line (x : I → ℝ) (i : I) :
    DifferentiableAt ℝ (Function.update x i) (x i) :=
  (hasFDerivAt_update x (x i)).differentiableAt

theorem hasDerivAt_line {F : (I → ℝ) → ℝ} {x : I → ℝ} {i : I}
    (hF : DifferentiableAt ℝ F x) :
    HasDerivAt (fun t ↦ F (Function.update x i t)) (coordinatePartial F x i) (x i) := by
  have hF' : DifferentiableAt ℝ F (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hF
  exact (hF'.comp (x i) (differentiableAt_update_line x i)).hasDerivAt

theorem coordinatePartial_eq_fderiv {F : (I → ℝ) → ℝ} {x : I → ℝ} (i : I)
    (hF : DifferentiableAt ℝ F x) :
    coordinatePartial F x i = fderiv ℝ F x (Pi.single i 1) := by
  have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  have hl : HasFDerivAt (Function.update x i)
      (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) (x i) :=
    hasFDerivAt_update x (x i)
  have h := (hF'.comp (x i) hl).hasDerivAt
  have hv : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ ℝ)) :
      ℝ →L[ℝ] (I → ℝ)) 1 = Pi.single i 1 := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [(hasDerivAt_line hF).unique h, ContinuousLinearMap.comp_apply, hv]

theorem contDiff_coordinatePartial {F : (I → ℝ) → ℝ} (i : I) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ coordinatePartial F x i) := by
  have heq : (fun x ↦ coordinatePartial F x i) = fun x ↦ fderiv ℝ F x (Pi.single i 1) :=
    funext fun x ↦ coordinatePartial_eq_fderiv i (diff_of_contDiff hF x)
  rw [heq]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fieldHessian_eq_fderiv {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (x : I → ℝ) (a b : I) :
    fieldHessian F x a b = fderiv ℝ (fderiv ℝ F) x (Pi.single b 1) (Pi.single a 1) := by
  have hd2 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  have heq : (fun y ↦ coordinatePartial F y a) = fun y ↦ fderiv ℝ F y (Pi.single a 1) :=
    funext fun y ↦ coordinatePartial_eq_fderiv a (diff_of_contDiff hF y)
  unfold fieldHessian
  rw [heq, coordinatePartial_eq_fderiv b
    ((hd2.differentiable (by simp) x).clm_apply (differentiableAt_const _))]
  rw [fderiv_clm_apply (hd2.differentiable (by simp) x) (differentiableAt_const _)]
  simp

theorem fieldHessian_symm {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (x : I → ℝ) (a b : I) :
    fieldHessian F x a b = fieldHessian F x b a := by
  rw [fieldHessian_eq_fderiv hF, fieldHessian_eq_fderiv hF]
  have hsymm : IsSymmSndFDerivAt ℝ F x :=
    ContDiffAt.isSymmSndFDerivAt (hF.contDiffAt (x := x)) (by simp)
  exact hsymm _ _

theorem fieldLaplacian_eq_sum (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    fieldLaplacian f x = ∑ k, fieldHessian f x k k :=
  rfl

theorem contDiff_fieldHessian {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (a b : I) :
    ContDiff ℝ ∞ (fun y ↦ fieldHessian F y a b) :=
  contDiff_coordinatePartial b (contDiff_coordinatePartial a hF)

theorem coordinatePartial_add {F G : (I → ℝ) → ℝ} {x : I → ℝ} {i : I}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordinatePartial (fun y ↦ F y + G y) x i =
      coordinatePartial F x i + coordinatePartial G x i :=
  ((hasDerivAt_line hF).add (hasDerivAt_line hG)).deriv

theorem coordinatePartial_neg {F : (I → ℝ) → ℝ} {x : I → ℝ} {i : I}
    (hF : DifferentiableAt ℝ F x) :
    coordinatePartial (fun y ↦ -F y) x i = -coordinatePartial F x i :=
  (hasDerivAt_line hF).neg.deriv

theorem coordinatePartial_const_mul {F : (I → ℝ) → ℝ} {x : I → ℝ} {i : I} (c : ℝ)
    (hF : DifferentiableAt ℝ F x) :
    coordinatePartial (fun y ↦ c * F y) x i = c * coordinatePartial F x i :=
  ((hasDerivAt_line hF).const_mul c).deriv

theorem coordinatePartial_mul {F G : (I → ℝ) → ℝ} {x : I → ℝ} {i : I}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordinatePartial (fun y ↦ F y * G y) x i =
      coordinatePartial F x i * G x + F x * coordinatePartial G x i := by
  have h := (hasDerivAt_line (i := i) hF).mul (hasDerivAt_line (i := i) hG)
  simp only [Function.update_eq_self] at h
  exact h.deriv

theorem coordinatePartial_sum {ι : Type} (s : Finset ι) (F : ι → (I → ℝ) → ℝ)
    {x : I → ℝ} {i : I} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    coordinatePartial (fun y ↦ ∑ k ∈ s, F k y) x i = ∑ k ∈ s, coordinatePartial (F k) x i :=
  (HasDerivAt.fun_sum (fun k hk ↦ hasDerivAt_line (hF k hk))).deriv

theorem coordinatePartial_fieldHessian_eq {U0 : (I → ℝ) → ℝ} (hU : ContDiff ℝ ∞ U0) (i j k : I)
    (x : I → ℝ) :
    coordinatePartial (fun y ↦ fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k) x j =
      fieldHessian (fun y ↦ fieldHessian U0 y i j) x k k := by
  have hmI : ContDiff ℝ ∞ (fun z ↦ coordinatePartial U0 z i) := contDiff_coordinatePartial i hU
  have hg : ContDiff ℝ ∞ (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial U0 w i) z k) :=
    contDiff_coordinatePartial k hmI
  have hfun : (fun y ↦ coordinatePartial (fun z ↦ coordinatePartial
      (fun w ↦ coordinatePartial U0 w i) z k) y j) =
      (fun y ↦ coordinatePartial (fun y' ↦ fieldHessian U0 y' i j) y k) := by
    funext y
    exact fieldHessian_symm hmI y k j
  calc coordinatePartial (fun y ↦ fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k) x j
      = fieldHessian (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial U0 w i) z k) x k j :=
        rfl
    _ = fieldHessian (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial U0 w i) z k) x j k :=
        fieldHessian_symm hg x k j
    _ = coordinatePartial (fun y ↦ coordinatePartial (fun z ↦ coordinatePartial
          (fun w ↦ coordinatePartial U0 w i) z k) y j) x k := rfl
    _ = coordinatePartial (fun y ↦ coordinatePartial (fun y' ↦ fieldHessian U0 y' i j) y k) x k := by
        rw [hfun]
    _ = fieldHessian (fun y ↦ fieldHessian U0 y i j) x k k := rfl

theorem hessian_core (U0 : (I → ℝ) → ℝ) (T TD : (I → ℝ) → ℝ) (c a : ℝ) (i j : I)
    (hU : ContDiff ℝ ∞ U0) (hcomm : ∀ x, TD x = coordinatePartial T x j)
    (hZ : ∀ x, T x + c / 2 * fieldLaplacian (fun y ↦ coordinatePartial U0 y i) x +
      c * a * ∑ k, coordinatePartial U0 x k *
        coordinatePartial (fun y ↦ coordinatePartial U0 y i) x k = 0) :
    ∀ x, TD x + c / 2 * fieldLaplacian (fun y ↦ fieldHessian U0 y i j) x +
      c * a * ∑ k, coordinatePartial U0 x k *
        coordinatePartial (fun y ↦ fieldHessian U0 y i j) x k =
      -(c * a) * ∑ k, fieldHessian U0 x i k * fieldHessian U0 x k j := by
  intro x
  have hmk : ∀ k, ContDiff ℝ ∞ (fun y ↦ coordinatePartial U0 y k) :=
    fun k ↦ contDiff_coordinatePartial k hU
  have hmI : ContDiff ℝ ∞ (fun y ↦ coordinatePartial U0 y i) := hmk i
  have hD : ContDiff ℝ ∞ (fun y ↦ fieldHessian U0 y i j) := contDiff_fieldHessian hU i j
  have hF : ∀ k, ContDiff ℝ ∞ (fun y ↦ fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k) :=
    fun k ↦ contDiff_fieldHessian hmI k k
  have hP : ∀ k, ContDiff ℝ ∞ (fun y ↦ coordinatePartial U0 y k *
      coordinatePartial (fun z ↦ coordinatePartial U0 z i) y k) :=
    fun k ↦ (hmk k).mul (contDiff_coordinatePartial k hmI)
  have hA : ContDiff ℝ ∞ (fun y ↦ c / 2 *
      ∑ k, fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k) :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦ hF k)
  have hB : ContDiff ℝ ∞ (fun y ↦ c * a * ∑ k, coordinatePartial U0 y k *
      coordinatePartial (fun z ↦ coordinatePartial U0 z i) y k) :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦ hP k)
  have hTfun : T = fun y ↦ -(c / 2 * ∑ k, fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k +
      c * a * ∑ k, coordinatePartial U0 y k *
        coordinatePartial (fun z ↦ coordinatePartial U0 z i) y k) := by
    funext y
    have h := hZ y
    rw [fieldLaplacian_eq_sum] at h
    linarith
  have hcT : coordinatePartial T x j = -(c / 2 *
      ∑ k, coordinatePartial (fun y ↦ fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k) x j +
      c * a * ∑ k, coordinatePartial (fun y ↦ coordinatePartial U0 y k *
        coordinatePartial (fun z ↦ coordinatePartial U0 z i) y k) x j) := by
    rw [hTfun, coordinatePartial_neg (diff_of_contDiff (hA.add hB) x),
      coordinatePartial_add (diff_of_contDiff hA x) (diff_of_contDiff hB x),
      coordinatePartial_const_mul _ (diff_of_contDiff (ContDiff.sum fun k _ ↦ hF k) x),
      coordinatePartial_const_mul _ (diff_of_contDiff (ContDiff.sum fun k _ ↦ hP k) x),
      coordinatePartial_sum _ _ (fun k _ ↦ diff_of_contDiff (hF k) x),
      coordinatePartial_sum _ _ (fun k _ ↦ diff_of_contDiff (hP k) x)]
  have E1 : ∀ k, coordinatePartial (fun y ↦ fieldHessian (fun z ↦ coordinatePartial U0 z i) y k k) x j =
      fieldHessian (fun y ↦ fieldHessian U0 y i j) x k k :=
    fun k ↦ coordinatePartial_fieldHessian_eq hU i j k x
  have E2 : ∀ k, coordinatePartial (fun y ↦ coordinatePartial U0 y k *
      coordinatePartial (fun z ↦ coordinatePartial U0 z i) y k) x j =
      fieldHessian U0 x k j * fieldHessian U0 x i k +
        coordinatePartial U0 x k * coordinatePartial (fun y ↦ fieldHessian U0 y i j) x k := by
    intro k
    rw [coordinatePartial_mul (diff_of_contDiff (hmk k) x)
      (diff_of_contDiff (contDiff_coordinatePartial k hmI) x)]
    have h2 : coordinatePartial (fun y ↦ coordinatePartial (fun z ↦ coordinatePartial U0 z i) y k)
        x j = coordinatePartial (fun y ↦ fieldHessian U0 y i j) x k :=
      fieldHessian_symm hmI x k j
    rw [h2]
    rfl
  rw [fieldLaplacian_eq_sum, hcomm x, hcT]
  simp only [E1, E2, Finset.sum_add_distrib]
  have hS : ∑ k, fieldHessian U0 x k j * fieldHessian U0 x i k =
      ∑ k, fieldHessian U0 x i k * fieldHessian U0 x k j :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  linear_combination (-(c * a)) * hS

end

end SpinGlass.W.GC014
