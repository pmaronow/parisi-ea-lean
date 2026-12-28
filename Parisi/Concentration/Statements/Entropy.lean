module
public import Parisi.Concentration.Statements.Milestones

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Local

def ConcSlopeStatement : Prop :=
  ∀ (n : ℕ) (Z : (Fin n → ℝ) → ℝ) (L : ℝ), lip L Z → Differentiable ℝ Z →
    ∀ x w, (fderiv ℝ Z x w) ^ 2 ≤ L ^ 2 * sqNorm w

def ConcGradientStatement : Prop :=
  ∀ (n : ℕ) (Z : (Fin n → ℝ) → ℝ) (L : ℝ),
    (∀ x w, (fderiv ℝ Z x w) ^ 2 ≤ L ^ 2 * sqNorm w) →
    ∀ x, energyGrad Z x ≤ L ^ 2

def ConcTiltBoundsStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (Z : (Fin n → ℝ) → ℝ),
    Continuous Z → concBounded Z → ∀ a : ℝ,
    concBounded (concTilt a Z) ∧ (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ concTilt a Z x) ∧
    Integrable (concTilt a Z) Q.toMeasure ∧
    Integrable (fun x => concTilt a Z x * Real.log (concTilt a Z x)) Q.toMeasure

def ConcHalfChainStatement : Prop :=
  ∀ (n : ℕ) (Z : (Fin n → ℝ) → ℝ), Differentiable ℝ Z → ∀ a : ℝ,
    Differentiable ℝ (concTilt (a / 2) Z) ∧
    (fun x => concTilt (a / 2) Z x ^ 2) = concTilt a Z ∧
    ∀ x, energyGrad (concTilt (a / 2) Z) x =
      a ^ 2 / 4 * concTilt a Z x * energyGrad Z x

def ConcEnergyStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (Z : (Fin n → ℝ) → ℝ) (L a : ℝ),
    (∀ x, energyGrad Z x ≤ L ^ 2) →
    concBounded (concTilt a Z) → Integrable (concTilt a Z) Q.toMeasure →
    (∀ x, energyGrad (concTilt (a / 2) Z) x =
      a ^ 2 / 4 * concTilt a Z x * energyGrad Z x) →
    (∃ K : ℝ, ∀ x, energyGrad (concTilt (a / 2) Z) x ≤ K) ∧
    Integrable (energyGrad (concTilt (a / 2) Z)) Q.toMeasure ∧
    2 * (∫ x, energyGrad (concTilt (a / 2) Z) x ∂Q.toMeasure) ≤
      a ^ 2 * L ^ 2 / 2 * ∫ x, concTilt a Z x ∂Q.toMeasure

def ConcLSIStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ), concPrepared Q V →
    ∀ g : (Fin n → ℝ) → ℝ, Differentiable ℝ g → concBounded g →
      (∃ K : ℝ, ∀ x, energyGrad g x ≤ K) → (∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ g x) →
      Integrable (energyGrad g) Q.toMeasure →
      concEntropy Q (fun x => g x ^ 2) ≤ 2 * ∫ x, energyGrad g x ∂Q.toMeasure

def ConcHerbstStatement : Prop :=
  ∀ (n : ℕ) (Q : Law (Fin n → ℝ)) (Z : (Fin n → ℝ) → ℝ) (L : ℝ),
    Continuous Z → concBounded Z →
    (∀ b : ℝ, Integrable (concTilt b Z) Q.toMeasure) →
    (∀ a : ℝ, 0 < a → concEntropy Q (concTilt a Z) ≤
      a ^ 2 * L ^ 2 / 2 * ∫ x, concTilt a Z x ∂Q.toMeasure) →
    concMGF Q Z L

end Parisi
