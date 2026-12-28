module

public import Parisi.Local.Analysis
public import Parisi.Vendor.Spin.SpinGlassOrder.External

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Parisi
open Local SpinGlass.Internal

def blCoords {I : Type} {n : ℕ} (e : Fin n ≃ I) : (Fin n → ℝ) ≃L[ℝ] (I → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : I => ℝ) e

def blCoordStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (f : (I → ℝ) → ℝ), ContDiff ℝ ∞ f → ∀ y i,
      coordinateDerivative (f ∘ blCoords e) y i =
        fderiv ℝ f (blCoords e y) (Pi.single (e i) 1)

def blSecondStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (U : (I → ℝ) → ℝ), ContDiff ℝ ∞ U →
    (∀ y i, coordinateDerivative (U ∘ blCoords e) y i =
      fderiv ℝ U (blCoords e y) (Pi.single (e i) 1)) →
    ∀ y i j, coordinateHessian (U ∘ blCoords e) y i j =
      fderiv ℝ (fderiv ℝ U) (blCoords e y) (Pi.single (e j) 1) (Pi.single (e i) 1)

def blFormStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (B : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, H i j = B (Pi.single (e j) 1) (Pi.single (e i) 1)) →
    ∀ v : Fin n → ℝ, sqNorm (blCoords e v) = sqNorm v ∧
      dotProduct v (H.mulVec v) = B (blCoords e v) (blCoords e v)

def blPositiveStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (U : (I → ℝ) → ℝ) (c : ℝ) (x : I → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    0 < c → ContDiff ℝ ∞ U → curvature c U x →
    (∀ i j, H i j = fderiv ℝ (fderiv ℝ U) x (Pi.single (e j) 1) (Pi.single (e i) 1)) →
    (∀ v : Fin n → ℝ, sqNorm (blCoords e v) = sqNorm v ∧
      dotProduct v (H.mulVec v) = secondDir U x (blCoords e v)) →
    H.PosDef ∧ ∀ v, c * sqNorm v ≤ dotProduct v (H.mulVec v)

def blInverseStatement : Prop :=
  ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ), 0 < c → H.PosDef →
    (∀ v, c * sqNorm v ≤ dotProduct v (H.mulVec v)) → ∀ g : Fin n → ℝ,
    0 ≤ dotProduct g (H⁻¹.mulVec g) ∧ c * dotProduct g (H⁻¹.mulVec g) ≤ sqNorm g

def blContinuousStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (U f : (I → ℝ) → ℝ), ContDiff ℝ ∞ U → ContDiff ℝ ∞ f →
    (∀ y i, coordinateDerivative (f ∘ blCoords e) y i =
      fderiv ℝ f (blCoords e y) (Pi.single (e i) 1)) →
    (∀ y i j, coordinateHessian (U ∘ blCoords e) y i j =
      fderiv ℝ (fderiv ℝ U) (blCoords e y) (Pi.single (e j) 1) (Pi.single (e i) 1)) →
    (∀ y, (coordinateHessian (U ∘ blCoords e) y).PosDef) →
    Continuous (inverseHessianEnergy (U ∘ blCoords e) (f ∘ blCoords e))

def blGradNormStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (f : (I → ℝ) → ℝ), ContDiff ℝ ∞ f → ∀ y,
    sqNorm (coordinateDerivative (f ∘ blCoords e) y) = energyGrad f (blCoords e y)

def blPointwiseStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (e : Fin n ≃ I)
    (U f : (I → ℝ) → ℝ) (c : ℝ),
    0 < c → ContDiff ℝ ∞ U → (∀ x, curvature c U x) → ContDiff ℝ ∞ f →
    (∀ y, (coordinateHessian (U ∘ blCoords e) y).PosDef) ∧
    Continuous (inverseHessianEnergy (U ∘ blCoords e) (f ∘ blCoords e)) ∧
    ∀ y, 0 ≤ inverseHessianEnergy (U ∘ blCoords e) (f ∘ blCoords e) y ∧
      c * inverseHessianEnergy (U ∘ blCoords e) (f ∘ blCoords e) y ≤ energyGrad f (blCoords e y)

end Parisi
