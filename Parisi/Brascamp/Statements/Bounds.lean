module

public import Parisi.Local.Analysis

@[expose] public section
open MeasureTheory
open scoped ContDiff
namespace Parisi
open Local

def blSmoothStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ)) (c : ℝ),
    0 < c → strongLaw c P → ∀ f : (I → ℝ) → ℝ, ContDiff ℝ ∞ f →
    Integrable (fun x => f x ^ 2) P.toMeasure → Integrable (energyGrad f) P.toMeasure →
    c * varOf P f ≤ ∫ x, energyGrad f x ∂P.toMeasure

def blLipschitzStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ)) (c : ℝ),
    0 < c → strongLaw c P → ∀ (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L → lip L f →
    Integrable (fun x => f x ^ 2) P.toMeasure ∧ c * varOf P f ≤ L ^ 2

end Parisi
