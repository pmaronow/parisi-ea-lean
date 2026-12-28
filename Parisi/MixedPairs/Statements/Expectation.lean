module
public import Parisi.Model.Public

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def mixedPairsBounded {X : Type} [MeasurableSpace X] (M : ℝ) (f : X → ℝ) : Prop :=
  Measurable f ∧ ∀ x, |f x| ≤ M

def MixedPairsBoundedIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (M : ℝ) (f : X → ℝ), mixedPairsBounded M f →
    Integrable f μ ∧ |∫ x, f x ∂μ| ≤ M

def MixedPairsSquareIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g h : X → ℝ), Integrable f μ → Integrable g μ → Integrable h μ →
    (∀ x, (f x - g x) ^ 2 ≤ h x) →
      ((∫ x, f x ∂μ) - (∫ x, g x ∂μ)) ^ 2 ≤ ∫ x, h x ∂μ

def MixedPairsIntegrabilityStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (M : ℝ) (f : (ℕ → Spin V) → ℝ),
    mixedPairsBounded M f →
    (∀ G : Law (Spin V), Integrable f (replicas G).toMeasure) ∧
    Integrable (fun G => ∫ σ, f σ ∂(replicas G).toMeasure) P.toMeasure

def MixedPairsSquareAverageStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (f g h : (ℕ → Spin V) → ℝ),
    mixedPairsBounded 1 f → mixedPairsBounded 1 g → mixedPairsBounded 4 h →
    (∀ σ, (f σ - g σ) ^ 2 ≤ h σ) →
      (average P f - average P g) ^ 2 ≤ average P h

end Parisi
