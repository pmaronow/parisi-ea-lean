module
public import Parisi.Brascamp.Statements.Energy
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp

namespace Parisi.Brascamp.Proofs

open scoped ContDiff
open SpinGlass.Internal

private lemma blCoords_apply_aux {I : Type} {n : ℕ} (e : Fin n ≃ I) (v : Fin n → ℝ) (k : I) :
    Parisi.blCoords e v k = v (e.symm k) := by
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : I => ℝ) e v (e.symm k)
  rw [Equiv.apply_symm_apply] at h
  exact h

private lemma blCoords_single_aux {I : Type} [DecidableEq I] {n : ℕ} (e : Fin n ≃ I)
    (i : Fin n) :
    Parisi.blCoords e (Pi.single i 1) = Pi.single (e i) 1 := by
  funext k
  rw [blCoords_apply_aux]
  simp [Pi.single_apply, Equiv.symm_apply_eq]

public theorem blCoord : Parisi.blCoordStatement := by
  intro I _ _ n e f hf y i
  have hu : HasDerivAt (Function.update y i) (Pi.single i (1 : ℝ)) (y i) :=
    hasDerivAt_update y i (y i)
  have hT : HasDerivAt (fun a => Parisi.blCoords e (Function.update y i a))
      (Parisi.blCoords e (Pi.single i 1)) (y i) :=
    (Parisi.blCoords e : (Fin n → ℝ) →L[ℝ] (I → ℝ)).hasFDerivAt.comp_hasDerivAt (y i) hu
  have hyy : Parisi.blCoords e (Function.update y i (y i)) = Parisi.blCoords e y := by
    rw [Function.update_eq_self]
  have hf' : HasFDerivAt f (fderiv ℝ f (Parisi.blCoords e y)) (Parisi.blCoords e y) :=
    ((hf.differentiable (by simp)) (Parisi.blCoords e y)).hasFDerivAt
  have hcomp : HasDerivAt (f ∘ fun a => Parisi.blCoords e (Function.update y i a))
      (fderiv ℝ f (Parisi.blCoords e y) (Parisi.blCoords e (Pi.single i 1))) (y i) :=
    hf'.comp_hasDerivAt_of_eq (x := y i) hT hyy.symm
  have hd := hcomp.deriv
  rw [blCoords_single_aux] at hd
  exact hd

end Parisi.Brascamp.Proofs
