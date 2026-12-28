-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GK.Statements
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GK055

open SpinGlass.BP.GRID0 Set
open scoped ContDiff Classical

noncomputable section

theorem coordinatePartial_eq_fderiv {V : Type} [Fintype V] {h : (V → ℝ) → ℝ}
    (hh : Differentiable ℝ h) (x : V → ℝ) (i : V) :
    coordinatePartial h x i = fderiv ℝ h x (Pi.single i 1) := by
  have h1 : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) :=
    hasDerivAt_update x i (x i)
  have h2 := (hh (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt (x i) h1
  rw [Function.update_eq_self] at h2
  unfold coordinatePartial
  exact h2.deriv

theorem differentiable_coordinatePartial {V : Type} [Fintype V] {h : (V → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h) (i : V) : Differentiable ℝ (fun y ↦ coordinatePartial h y i) := by
  have hfd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfun : (fun y ↦ coordinatePartial h y i) = fun y ↦ fderiv ℝ h y (Pi.single i 1) :=
    funext fun y ↦ coordinatePartial_eq_fderiv (hh.differentiable (by norm_num)) y i
  rw [hfun]
  exact hfd.clm_apply (differentiable_const _)

theorem coordinatePartial_add {V : Type} [Fintype V] {A B : (V → ℝ) → ℝ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (x : V → ℝ) (i : V) :
    coordinatePartial (fun y ↦ A y + B y) x i =
      coordinatePartial A x i + coordinatePartial B x i := by
  have hAB : Differentiable ℝ (fun y ↦ A y + B y) := hA.add hB
  have hderiv : fderiv ℝ (fun y ↦ A y + B y) x = fderiv ℝ A x + fderiv ℝ B x :=
    ((hA x).hasFDerivAt.add (hB x).hasFDerivAt).fderiv
  rw [coordinatePartial_eq_fderiv hAB x i, hderiv,
    coordinatePartial_eq_fderiv hA x i, coordinatePartial_eq_fderiv hB x i]
  rfl

theorem coordinatePartial_mul {V : Type} [Fintype V] {f g : (V → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : V → ℝ) (i : V) :
    coordinatePartial (fun y ↦ f y * g y) x i =
      f x * coordinatePartial g x i + g x * coordinatePartial f x i := by
  have hfg : Differentiable ℝ (fun y ↦ f y * g y) := hf.mul hg
  have hderiv : fderiv ℝ (fun y ↦ f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    ((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv
  rw [coordinatePartial_eq_fderiv hfg x i, hderiv,
    coordinatePartial_eq_fderiv hg x i, coordinatePartial_eq_fderiv hf x i]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem fieldHessian_mul {V : Type} [Fintype V] {f g : (V → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : V → ℝ) (i j : V) :
    fieldHessian (fun y ↦ f y * g y) x i j =
      f x * fieldHessian g x i j + g x * fieldHessian f x i j +
        (coordinatePartial f x j * coordinatePartial g x i +
          coordinatePartial f x i * coordinatePartial g x j) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hG : Differentiable ℝ (fun y ↦ coordinatePartial g y i) :=
    differentiable_coordinatePartial hg i
  have hK : Differentiable ℝ (fun y ↦ coordinatePartial f y i) :=
    differentiable_coordinatePartial hf i
  have hfun : (fun y ↦ coordinatePartial (fun z ↦ f z * g z) y i) =
      fun y ↦ f y * coordinatePartial g y i + g y * coordinatePartial f y i :=
    funext fun y ↦ coordinatePartial_mul hfd hgd y i
  have hA1 : Differentiable ℝ (fun y ↦ f y * coordinatePartial g y i) := hfd.mul hG
  have hB1 : Differentiable ℝ (fun y ↦ g y * coordinatePartial f y i) := hgd.mul hK
  unfold fieldHessian
  rw [hfun]
  have hsum := coordinatePartial_add hA1 hB1 x j
  rw [hsum, coordinatePartial_mul hfd hG x j, coordinatePartial_mul hgd hK x j]
  ring

theorem fieldLaplacian_eq_sum {V : Type} [Fintype V] (h : (V → ℝ) → ℝ) (x : V → ℝ) :
    fieldLaplacian h x = ∑ i, fieldHessian h x i i := rfl

theorem hasDerivAt_coord {V : Type} [Fintype V] {g : (V → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (y : V → ℝ) (i : V) :
    HasDerivAt (fun s ↦ g (Function.update y i s)) (coordinatePartial g y i) (y i) := by
  have h1 : HasFDerivAt g (fderiv ℝ g (Function.update y i (y i))) (Function.update y i (y i)) :=
    (hg _).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))
  rw [Function.update_eq_self] at h2
  have h3 : coordinatePartial g y i = fderiv ℝ g y (Pi.single i 1) := by
    unfold coordinatePartial
    exact h2.deriv
  rw [h3]
  exact h2

theorem coordinatePartial_exp {V : Type} [Fintype V] {F : (V → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (a : ℝ) (y : V → ℝ) (i : V) :
    coordinatePartial (fun z ↦ Real.exp (a * F z)) y i =
      Real.exp (a * F y) * (a * coordinatePartial F y i) := by
  have h1 := ((hasDerivAt_coord hF y i).const_mul a).exp
  simp only [Function.update_eq_self] at h1
  unfold coordinatePartial
  exact h1.deriv

theorem fieldHessian_exp {V : Type} [Fintype V] {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (a : ℝ) (y : V → ℝ) (i j : V) :
    fieldHessian (fun z ↦ Real.exp (a * F z)) y i j =
      Real.exp (a * F y) *
        (a * fieldHessian F y i j + a ^ 2 * (coordinatePartial F y i * coordinatePartial F y j)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hQ : (fun z ↦ coordinatePartial (fun w ↦ Real.exp (a * F w)) z i) =
      fun z ↦ Real.exp (a * F z) * (a * coordinatePartial F z i) :=
    funext fun z ↦ coordinatePartial_exp hFd a z i
  have h1 : HasDerivAt (fun s ↦ Real.exp (a * F (Function.update y j s)))
      (Real.exp (a * F y) * (a * coordinatePartial F y j)) (y j) := by
    have h := ((hasDerivAt_coord hFd y j).const_mul a).exp
    simp only [Function.update_eq_self] at h
    exact h
  have h2 : HasDerivAt (fun s ↦ a * coordinatePartial F (Function.update y j s) i)
      (a * fieldHessian F y i j) (y j) :=
    (hasDerivAt_coord (differentiable_coordinatePartial hF i) y j).const_mul a
  have hmain := h1.mul h2
  unfold fieldHessian
  rw [hQ]
  refine Eq.trans hmain.deriv ?_
  simp only [Function.update_eq_self]
  unfold fieldHessian
  ring

end

end SpinGlass.W.GK055
