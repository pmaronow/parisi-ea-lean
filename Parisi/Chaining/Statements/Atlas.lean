module
public import Parisi.Chaining.Statements.Gaussian
public import Parisi.Chaining.Statements.Image
public import Parisi.Vendor.Atlas.MathlibExt.Probability.GenericChaining

@[expose] public section
noncomputable section

namespace Parisi
open MeasureTheory ProbabilityTheory Contracts Local
open MathlibExt.Probability.GenericChaining
open scoped ENNReal

def ChainingUpperStatement : Prop :=
  ∀ (T I : Type) [Fintype I] [Nonempty I] [MetricSpace I]
    (P : Law (T → ℝ)) (r : I → T),
    (∀ i, Integrable (fun x => x (r i)) P.toMeasure) →
    (∀ i, (∫ x, x (r i) ∂P.toMeasure) = 0) →
    (∀ i j, ∀ t : ℝ, 0 < t →
      P.toMeasure.real {x | t ≤ |x (r i) - x (r j)|} ≤
        2 * Real.exp (-(t ^ 2) / (2 * dist i j ^ 2))) →
    (∫ x, ⨆ i, x (r i) ∂P.toMeasure) ≤
      10 * (gammaFunctional 2 (edist : I → I → ℝ≥0∞)).toReal

def ChainingMajorizingStatement : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ (J I : Type) [Fintype J] [Fintype I] [Nonempty I] [MetricSpace I]
    (a : I → J → ℝ),
    (∀ i, Measurable (lin (a i))) →
    (∀ i, Integrable (lin (a i)) (iid J).toMeasure) →
    (∀ i, (∫ g, lin (a i) g ∂(iid J).toMeasure) = 0) →
    Measurable (fun (g : J → ℝ) i => lin (a i) g) →
    IsGaussian ((iid J).toMeasure.map fun g i => lin (a i) g) →
    ((edist : I → I → ℝ≥0∞) =
      fun i j => eLpNorm (fun g => lin (a i) g - lin (a j) g) 2 (iid J).toMeasure) →
    gammaFunctional 2 (edist : I → I → ℝ≥0∞) ≤
      ENNReal.ofReal L * ENNReal.ofReal (∫ g, ⨆ i, lin (a i) g ∂(iid J).toMeasure)

def ChainingWidthStatement : Prop :=
  GaussianStatement →
    ∃ L : ℝ, 0 < L ∧ ∀ (J I : Type) [Fintype J] [Fintype I] [Nonempty I] [MetricSpace I]
      (a : I → J → ℝ),
      (∀ i j, dist i j ^ 2 = sqNorm (a i - a j)) →
      Integrable (fun g => ⨆ i, lin (a i) g) (iid J).toMeasure ∧
      0 ≤ (∫ g, ⨆ i, lin (a i) g ∂(iid J).toMeasure) ∧
      (Subsingleton I → (∫ g, ⨆ i, lin (a i) g ∂(iid J).toMeasure) = 0) ∧
      gammaFunctional 2 (edist : I → I → ℝ≥0∞) ≤
        ENNReal.ofReal L * ENNReal.ofReal (∫ g, ⨆ i, lin (a i) g ∂(iid J).toMeasure)

def ChainingComparisonStatement : Prop := GaussianStatement → ChainingMetricStatement

end Parisi
