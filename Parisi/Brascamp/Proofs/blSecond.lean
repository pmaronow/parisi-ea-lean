module
public import Parisi.Brascamp.Statements.Energy
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace Parisi.Brascamp.Proofs

open scoped ContDiff
open Parisi Parisi.Local SpinGlass.Internal Function

private theorem blCoords_apply_e {I : Type} [DecidableEq I] {n : ℕ} (e : Fin n ≃ I)
    (x : Fin n → ℝ) (k : Fin n) : blCoords e x (e k) = x k :=
  Equiv.piCongrLeft_apply_apply (fun _ : I => ℝ) e x k

private theorem blCoords_single {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (e : Fin n ≃ I)
    (j : Fin n) : blCoords e (Pi.single j 1) = Pi.single (e j) 1 := by
  funext k
  obtain ⟨m, rfl⟩ := e.surjective k
  rw [blCoords_apply_e]
  simp [Pi.single_apply]

private theorem hessian_eq {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (e : Fin n ≃ I)
    (U : (I → ℝ) → ℝ) (hU : ContDiff ℝ ∞ U)
    (hU1 : ∀ y i, coordinateDerivative (U ∘ blCoords e) y i =
      fderiv ℝ U (blCoords e y) (Pi.single (e i) 1))
    (y : Fin n → ℝ) (i j : Fin n) :
    coordinateHessian (U ∘ blCoords e) y i j =
      fderiv ℝ (fderiv ℝ U) (blCoords e y) (Pi.single (e j) 1) (Pi.single (e i) 1) := by
  have hGc : ContDiff ℝ ∞ (fderiv ℝ U) := (contDiff_infty_iff_fderiv.mp hU).2
  have hG : Differentiable ℝ (fderiv ℝ U) := hGc.differentiable (by simp)
  have hfun : (fun z => coordinateDerivative (U ∘ blCoords e) z i) =
      fun z => fderiv ℝ U (blCoords e z) (Pi.single (e i) 1) :=
    funext fun z => hU1 z i

  have hL : HasFDerivAt (blCoords e : (Fin n → ℝ) →L[ℝ] (I → ℝ))
      (blCoords e : (Fin n → ℝ) →L[ℝ] (I → ℝ)) (update y j (y j)) :=
    ContinuousLinearMap.hasFDerivAt (blCoords e : (Fin n → ℝ) →L[ℝ] (I → ℝ))
  have h1 : HasDerivAt (update y j) (Pi.single j 1) (y j) := hasDerivAt_update y j (y j)
  have h2 := hL.comp_hasDerivAt (y j) h1
  have hLs : (blCoords e : (Fin n → ℝ) →L[ℝ] (I → ℝ)) (Pi.single j 1) =
      Pi.single (e j) 1 := blCoords_single e j
  rw [hLs] at h2
  have hpath : HasDerivAt (fun a => blCoords e (update y j a)) (Pi.single (e j) 1) (y j) := h2
  have hx : blCoords e y = blCoords e (update y j (y j)) := by
    rw [update_eq_self]
  have hD : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (blCoords e y)) (blCoords e y) :=
    (hG (blCoords e y)).hasFDerivAt
  have hD' : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (blCoords e y))
      (blCoords e (update y j (y j))) := by
    rw [← hx]
    exact hD
  have hd : HasDerivAt (fun a => fderiv ℝ U (blCoords e (update y j a)))
      (fderiv ℝ (fderiv ℝ U) (blCoords e y) (Pi.single (e j) 1)) (y j) :=
    hD'.comp_hasDerivAt (y j) hpath
  have key : HasDerivAt (fun a => fderiv ℝ U (blCoords e (update y j a)) (Pi.single (e i) 1))
      (fderiv ℝ (fderiv ℝ U) (blCoords e y) (Pi.single (e j) 1) (Pi.single (e i) 1)) (y j) :=
    (hd.clm_apply (hasDerivAt_const (y j) (Pi.single (e i) 1))).congr_deriv (by simp)
  unfold coordinateHessian
  rw [hfun]
  unfold coordinateDerivative
  exact key.deriv

public theorem blSecond : Parisi.blSecondStatement := by
  intro I _ _ n e U hU hU1 y i j
  exact hessian_eq e U hU hU1 y i j

end Parisi.Brascamp.Proofs
