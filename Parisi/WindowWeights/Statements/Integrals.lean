module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section
namespace Parisi
open MeasureTheory

def wwPairSum {V Ω : Type} [Fintype V] (w : V → ℝ) (f : V → V → Ω → ℝ)
    (s : Ω) : ℝ :=
  ∑ y, ∑ z, w y * w z * f y z s

def wwBoundedIntegralsStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (K : X → ProbabilityMeasure Y) (f : Y → ℝ) (C : ℝ),
    Measurable K → Measurable f → (∀ s, |f s| ≤ C) →
    (∀ x, Integrable f (K x).toMeasure) ∧
      Measurable (fun x => ∫ s, f s ∂(K x).toMeasure) ∧
      Integrable (fun x => ∫ s, f s ∂(K x).toMeasure) P.toMeasure

def wwIntegralPairsStatement : Prop :=
  ∀ (V Ω : Type) [Fintype V] [MeasurableSpace Ω] (μ : Measure Ω)
    (w : V → ℝ) (f : V → V → Ω → ℝ),
    (∀ y z, Measurable (f y z)) → (∀ y z, Integrable (f y z) μ) →
    Measurable (wwPairSum w f) ∧ Integrable (wwPairSum w f) μ ∧
      (∫ s, wwPairSum w f s ∂μ) = ∑ y, ∑ z, w y * w z * ∫ s, f y z s ∂μ

def wwMixPairsStatement : Prop :=
  ∀ (V X Y : Type) [Fintype V] [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (K : X → ProbabilityMeasure Y)
    (w : V → ℝ) (f : V → V → Y → ℝ) (C : ℝ),
    Measurable K → (∀ y z, Measurable (f y z)) → (∀ y z s, |f y z s| ≤ C) →
    Measurable (wwPairSum w f) ∧
    (∀ x, Integrable (wwPairSum w f) (K x).toMeasure) ∧
    Measurable (fun x => ∫ s, wwPairSum w f s ∂(K x).toMeasure) ∧
    Integrable (fun x => ∫ s, wwPairSum w f s ∂(K x).toMeasure) P.toMeasure ∧
    (∫ x, ∫ s, wwPairSum w f s ∂(K x).toMeasure ∂P.toMeasure) =
      ∑ y, ∑ z, w y * w z * ∫ x, ∫ s, f y z s ∂(K x).toMeasure ∂P.toMeasure

end Parisi
