-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GC.Statements
public import Mathlib.Analysis.Calculus.Deriv.Pi

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.W.GC013

open SpinGlass.BP.GRID0 SpinGlass.BP.GC MeasureTheory Set
open scoped BigOperators Classical ContDiff

noncomputable section

theorem hasDerivAt_line_of_differentiable {V : Type} [Fintype V] {f : (V → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (x : V → ℝ) (i : V) :
    HasDerivAt (fun s ↦ f (Function.update x i s)) (coordinatePartial f x i) (x i) := by
  have hd : DifferentiableAt ℝ (fun s ↦ f (Function.update x i s)) (x i) :=
    (hf (Function.update x i (x i))).comp (x i) (hasDerivAt_update x i (x i)).differentiableAt
  unfold coordinatePartial
  exact hd.hasDerivAt

theorem hasDerivAt_line_of_contDiff {V : Type} [Fintype V] {f : (V → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : V → ℝ) (i : V) :
    HasDerivAt (fun s ↦ f (Function.update x i s)) (coordinatePartial f x i) (x i) :=
  hasDerivAt_line_of_differentiable (hf.differentiable (by simp)) x i

theorem contDiff_coordinatePartial {V : Type} [Fintype V] {f : (V → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : V) :
    ContDiff ℝ ∞ (fun y ↦ coordinatePartial f y i) := by
  have hfun : (fun y ↦ coordinatePartial f y i) = fun y ↦ fderiv ℝ f y (Pi.single i 1) := by
    funext y
    unfold coordinatePartial
    have hd : DifferentiableAt ℝ f (Function.update y i (y i)) :=
      (hf.differentiable (by simp)) _
    have h := hd.hasFDerivAt.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))
    rw [Function.update_eq_self] at h
    exact h.deriv
  rw [hfun]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem fieldLaplacian_eq {V : Type} [Fintype V] (g : (V → ℝ) → ℝ) (y : V → ℝ) :
    fieldLaplacian g y = ∑ k, coordinatePartial (fun w ↦ coordinatePartial g w k) y k := by
  simp [fieldLaplacian, fieldHessian, Matrix.trace]

theorem contDiff_slice {V : Type} [Fintype V] {F : ℝ → (V → ℝ) → ℝ} {l u r : ℝ}
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc l u ×ˢ univ)) (hr : r ∈ Icc l u) :
    ContDiff ℝ ∞ (F r) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : V → ℝ ↦ ((r, y) : ℝ × (V → ℝ))) univ :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have h2 : MapsTo (fun y : V → ℝ ↦ ((r, y) : ℝ × (V → ℝ))) univ (Icc l u ×ˢ univ) :=
    fun y _ ↦ ⟨hr, mem_univ _⟩
  exact contDiffOn_univ.mp (hF.comp h1 h2)

theorem core_identity {V : Type} [Fintype V] (G : (V → ℝ) → ℝ) (hG : ContDiff ℝ ∞ G)
    (c a : ℝ) (i : V) (x : V → ℝ)
    (hsymG : ∀ y : V → ℝ, ∀ j k : V, fieldHessian G y j k = fieldHessian G y k j)
    (hsymM : ∀ k : V, ∀ (y : V → ℝ) (j l : V),
      fieldHessian (fun z ↦ coordinatePartial G z k) y j l =
        fieldHessian (fun z ↦ coordinatePartial G z k) y l j) :
    coordinatePartial (fun y ↦ -(c / 2) * (fieldLaplacian G y +
        a * ∑ j, (coordinatePartial G y j) ^ 2)) x i +
      c / 2 * fieldLaplacian (fun y ↦ coordinatePartial G y i) x +
      c * a * ∑ j, coordinatePartial G x j *
        coordinatePartial (fun y ↦ coordinatePartial G y i) x j = 0 := by
  have hM : ∀ j, ContDiff ℝ ∞ (fun y ↦ coordinatePartial G y j) :=
    fun j ↦ contDiff_coordinatePartial hG j
  have hMM : ∀ k j, ContDiff ℝ ∞
      (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w k) z j) :=
    fun k j ↦ contDiff_coordinatePartial (hM k) j

  have hHline : HasDerivAt (fun s ↦ fieldLaplacian G (Function.update x i s))
      (∑ k, coordinatePartial (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w k) z k) x i)
      (x i) := by
    have h := HasDerivAt.sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) ↦
      hasDerivAt_line_of_contDiff (hMM k k) x i)
    convert h using 1
    funext s
    simp only [fieldLaplacian_eq, Finset.sum_apply]

  have hSq : ∀ j, HasDerivAt (fun s ↦ (coordinatePartial G (Function.update x i s) j) ^ 2)
      (2 * coordinatePartial G x j * coordinatePartial (fun y ↦ coordinatePartial G y j) x i)
      (x i) := by
    intro j
    have h := (hasDerivAt_line_of_contDiff (hM j) x i).pow 2
    convert h using 1
    simp only [Nat.cast_ofNat, Function.update_eq_self]
    ring
  have hSqS : HasDerivAt (fun s ↦ ∑ j, (coordinatePartial G (Function.update x i s) j) ^ 2)
      (∑ j, 2 * coordinatePartial G x j * coordinatePartial (fun y ↦ coordinatePartial G y j) x i)
      (x i) := by
    convert HasDerivAt.sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) ↦ hSq j) using 1
    funext s
    simp [Finset.sum_apply]

  have hK : coordinatePartial (fun y ↦ -(c / 2) * (fieldLaplacian G y +
        a * ∑ j, (coordinatePartial G y j) ^ 2)) x i =
      -(c / 2) * (∑ k, coordinatePartial
          (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w k) z k) x i +
        a * ∑ j, 2 * coordinatePartial G x j *
          coordinatePartial (fun y ↦ coordinatePartial G y j) x i) := by
    have hKline := (hHline.add (hSqS.const_mul a)).const_mul (-(c / 2))
    unfold coordinatePartial
    exact hKline.deriv

  have h3 : ∀ k, coordinatePartial (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w k) z k) x i =
      coordinatePartial (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w i) z k) x k := by
    intro k
    have e1 := hsymM k x k i
    have e2 : (fun y ↦ coordinatePartial (fun z ↦ coordinatePartial G z k) y i) =
        (fun y ↦ coordinatePartial (fun z ↦ coordinatePartial G z i) y k) := by
      funext y
      exact hsymG y k i
    unfold fieldHessian at e1
    rw [e2] at e1
    exact e1

  have h2 : ∀ j, coordinatePartial (fun y ↦ coordinatePartial G y j) x i =
      coordinatePartial (fun y ↦ coordinatePartial G y i) x j :=
    fun j ↦ hsymG x j i
  have hA : ∑ k, coordinatePartial
        (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w k) z k) x i =
      ∑ k, coordinatePartial (fun z ↦ coordinatePartial (fun w ↦ coordinatePartial G w i) z k) x k :=
    Finset.sum_congr rfl (fun k _ ↦ h3 k)
  have hS : ∑ j, 2 * coordinatePartial G x j *
        coordinatePartial (fun y ↦ coordinatePartial G y j) x i =
      2 * ∑ j, coordinatePartial G x j *
        coordinatePartial (fun y ↦ coordinatePartial G y i) x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ ↦ by rw [h2 j]; ring)
  rw [hK, hA, hS, fieldLaplacian_eq (fun y ↦ coordinatePartial G y i) x]
  ring

theorem main : SpinGlass.BP.GC.MagnetizationGenerator := by
  intro hK hSJ hTJ hPC V _ p hp hcell
  have hKu : SpinGlass.BP.GRID0.GridKernel := hK
  unfold SpinGlass.BP.GRID0.GridKernel at hKu
  obtain ⟨-, -, hVal⟩ := hKu
  obtain ⟨-, -, -, -, -, -, -, -, -, hHJ, -, -, -, -⟩ := hVal V p hp
  intro l u hcellLU b i
  dsimp only
  intro r hr x
  have hl : l < u := hcellLU.2.1
  have hSmooth : ContDiffOn ℝ ∞ (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ) :=
    (hcell l u hcellLU).smooth b
  have hG : ContDiff ℝ ∞ (p.potential b r) := contDiff_slice hSmooth hr
  have hsymG : ∀ (y : V → ℝ) (j k : V),
      fieldHessian (p.potential b r) y j k = fieldHessian (p.potential b r) y k j :=
    fun y j k ↦ (hPC hSJ hTJ V l u (p.potential b) hl hSmooth r hr y j k).1
  have hsymM : ∀ k : V, ∀ (y : V → ℝ) (j m : V),
      fieldHessian (fun z ↦ coordinatePartial (p.potential b r) z k) y j m =
        fieldHessian (fun z ↦ coordinatePartial (p.potential b r) z k) y m j := by
    intro k y j m
    have hUk : ContDiffOn ℝ ∞
        (Function.uncurry (fun s z ↦ coordinatePartial (p.potential b s) z k))
        (Icc l u ×ˢ univ) :=
      (hSJ V l u (p.potential b) hl hSmooth [k]).1
    exact (hPC hSJ hTJ V l u (fun s z ↦ coordinatePartial (p.potential b s) z k) hl hUk
      r hr y j m).1
  have hdt : timePartial l u (fun s y ↦ p.magnetization b s y i) r x =
      coordinatePartial (fun y ↦ -(p.variances.2.1 / 2) * (fieldLaplacian (p.potential b r) y +
        cumulative p.law l * ∑ j, (coordinatePartial (p.potential b r) y j) ^ 2)) x i := by
    refine ((hPC hSJ hTJ V l u (p.potential b) hl hSmooth r hr x i i).2).trans ?_
    congr 1
    funext y
    exact (hHJ l u hcellLU r hr b y).derivWithin ((uniqueDiffOn_Icc hl) r hr)
  have key := core_identity (p.potential b r) hG p.variances.2.1 (cumulative p.law l) i x
    hsymG hsymM
  unfold SpinGlass.BP.GRID0.Trial.generator
  rw [hdt]
  exact key

end

end SpinGlass.W.GC013
