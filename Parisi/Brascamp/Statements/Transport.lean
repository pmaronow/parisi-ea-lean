module

public import Parisi.Brascamp.Statements.Energy
public import Parisi.Brascamp.Statements.Bounds

@[expose] public section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace Parisi
open Local SpinGlass.Internal

def blNormalizeStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)) (U : (I → ℝ) → ℝ),
    Continuous U → densityOn P univ U →
    ∃ Z : ℝ≥0∞, 0 < Z ∧ Z < ⊤ ∧ (∫⁻ x, ENNReal.ofReal (Real.exp (-U x))) = Z ∧
      P.toMeasure = Z⁻¹ • volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))

def blReindexStatement : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (e : Fin n ≃ I)
    (P : Law (I → ℝ)) (U : (I → ℝ) → ℝ) (Z : ℝ≥0∞),
    (∫⁻ x, ENNReal.ofReal (Real.exp (-U x))) = Z →
    P.toMeasure = Z⁻¹ • volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))) →
    (∫⁻ y, ENNReal.ofReal (Real.exp (-U (blCoords e y)))) = Z ∧
      MeasurePreserving (blCoords e) (boltzmannLaw (U ∘ blCoords e)) P.toMeasure

def blDensityStatement : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (e : Fin n ≃ I)
    (P : Law (I → ℝ)) (U : (I → ℝ) → ℝ), Continuous U → densityOn P univ U →
    0 < (∫⁻ y, ENNReal.ofReal (Real.exp (-U (blCoords e y)))) ∧
    (∫⁻ y, ENNReal.ofReal (Real.exp (-U (blCoords e y)))) < ⊤ ∧
    MeasurePreserving (blCoords e) (boltzmannLaw (U ∘ blCoords e)) P.toMeasure

def blKLSStatement : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (e : Fin n ≃ I) (P : Law (I → ℝ))
    (U f : (I → ℝ) → ℝ), ContDiff ℝ ∞ U → ContDiff ℝ ∞ f →
    (∀ y, (coordinateHessian (U ∘ blCoords e) y).PosDef) →
    0 < (∫⁻ y, ENNReal.ofReal (Real.exp (-U (blCoords e y)))) →
    (∫⁻ y, ENNReal.ofReal (Real.exp (-U (blCoords e y)))) < ⊤ →
    MeasurePreserving (blCoords e) (boltzmannLaw (U ∘ blCoords e)) P.toMeasure →
    Integrable (fun x => f x ^ 2) P.toMeasure →
    Integrable (inverseHessianEnergy (U ∘ blCoords e) (f ∘ blCoords e))
      (boltzmannLaw (U ∘ blCoords e)) →
    varOf P f ≤ ∫ y, inverseHessianEnergy (U ∘ blCoords e) (f ∘ blCoords e) y
      ∂boltzmannLaw (U ∘ blCoords e)

def blIntegralStatement : Prop :=
  ∀ (I : Type) [Fintype I] (n : ℕ) (e : Fin n ≃ I) (P : Law (I → ℝ))
    (μ : Measure (Fin n → ℝ)) (q : (Fin n → ℝ) → ℝ) (g : (I → ℝ) → ℝ) (c : ℝ),
    0 < c → MeasurePreserving (blCoords e) μ P.toMeasure →
    Continuous q → Integrable g P.toMeasure → (∀ y, 0 ≤ q y ∧ c * q y ≤ g (blCoords e y)) →
    Integrable q μ ∧ c * (∫ y, q y ∂μ) ≤ ∫ x, g x ∂P.toMeasure

end Parisi
