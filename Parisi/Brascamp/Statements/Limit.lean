module

public import Parisi.Brascamp.Statements.Moments

@[expose] public section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace Parisi
open Local

def blDirectionStatement : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L →
    ContDiff ℝ ∞ f → LipschitzWith L.toNNReal (f ∘ blRaw I) →
    ∀ x v, (fderiv ℝ f x v) ^ 2 ≤ L ^ 2 * sqNorm v

def blDualStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (L : ℝ) (B : (I → ℝ) →L[ℝ] ℝ),
    (∀ v, (B v) ^ 2 ≤ L ^ 2 * sqNorm v) →
    (∑ i, (B (Pi.single i 1)) ^ 2) ≤ L ^ 2

def blGradientStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (L : ℝ) (f : (I → ℝ) → ℝ),
    0 ≤ L → ContDiff ℝ ∞ f → lip L f → ∀ x, energyGrad f x ≤ L ^ 2

def blAverageStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ))
    (L : ℝ) (f : (I → ℝ) → ℝ), ContDiff ℝ ∞ f → (∀ x, energyGrad f x ≤ L ^ 2) →
    Integrable (energyGrad f) P.toMeasure ∧ (∫ x, energyGrad f x ∂P.toMeasure) ≤ L ^ 2

def blSmoothLipStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ)) (c : ℝ),
    0 < c → strongLaw c P → ∀ (L : ℝ) (f : (I → ℝ) → ℝ),
    0 ≤ L → ContDiff ℝ ∞ f → lip L f →
    Integrable (fun x => f x ^ 2) P.toMeasure ∧ c * varOf P f ≤ L ^ 2

def blVarianceLimitStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)) (L : ℝ)
    (f : (I → ℝ) → ℝ) (g : ℕ → (I → ℝ) → ℝ), 0 ≤ L →
    Continuous f → Integrable (fun x => f x ^ 2) P.toMeasure →
    (∀ n, Continuous (g n)) → (∀ n, Integrable (fun x => g n x ^ 2) P.toMeasure) →
    (∀ n x, |g n x - f x| ≤ L * (1 / ((n : ℝ) + 1))) →
    Tendsto (fun n => varOf P (g n)) atTop (𝓝 (varOf P f))

end Parisi
