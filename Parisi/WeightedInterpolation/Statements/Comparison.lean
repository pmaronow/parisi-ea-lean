module
public import Parisi.WeightedInterpolation.Statements.Arc

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.WeightedInterpolation

def rate {I : Type} [Fintype I] {m : ℕ} (w : I → ℝ) (U V : Factor I m) (u : ℝ) : ℝ :=
  let C := contracted w U V (Real.sqrt u) (Real.sqrt (1-u))
  ((∫ z, C (gram U) z ∂joint m) - (∫ z, C (gram V) z ∂joint m)) / 2

def RateReductionStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ),
    Integrable f μ → Integrable g μ →
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ a b : ℝ, (∫ z, f z ∂μ) = Real.sqrt u * a →
      (∫ z, g z ∂μ) = Real.sqrt (1-u) * b →
      (∫ z, scale u * f z - scale (1-u) * g z ∂μ) = (a - b) / 2

def RateFormulaStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n) (u : ℝ), u ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (expectation w U V) (rate w U V u) u

def RateBoundStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n) (D : ℝ), (∀ i j, gram V i j ≤ gram U i j) →
      (∀ i, gram U i i - gram V i i ≤ D) → ∀ u : ℝ, rate w U V u ≤ D / 2

def FactorComparisonStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n) (D : ℝ), (∀ i j, gram V i j ≤ gram U i j) →
      (∀ i, gram U i i - gram V i i ≤ D) →
      expectation w U V 1 ≤ expectation w U V 0 + D / 2

end Parisi.WeightedInterpolation
