module
public import Parisi.CavityEvaluation.Statements.Fiber
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

def ceAverageIntegralStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ν : Law ℝ) (f : ℝ → ℝ), Integrable f ν.toMeasure →
    Integrable (ceAverage n f) (ceProduct n ν) ∧
    (∫ x, ceAverage n f x ∂ceProduct n ν) = ∫ y, f y ∂ν.toMeasure

def ceAverageL2Statement : Prop :=
  ∀ (n : ℕ) (ν : Law ℝ) (f : ℝ → ℝ), MemLp f 2 ν.toMeasure →
    MemLp (ceAverage n f) 2 (ceProduct n ν)

def ceVarianceScaleStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ν : Law ℝ) (f : ℝ → ℝ), MemLp f 2 ν.toMeasure →
    ProbabilityTheory.variance (ceAverage n f) (ceProduct n ν) = ProbabilityTheory.variance f ν.toMeasure / n

def ceSampleVarianceStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ν : Law ℝ) (h : ℝ),
    Integrable ceEnvelope ν.toMeasure → MemLp (ceU h) 2 ν.toMeasure →
    let d := fun x => ceAverage n (ceU h) x - ceMean h ν
    Integrable (fun x => d x ^ 2) (ceProduct n ν) ∧
    (∫ x, d x ^ 2 ∂ceProduct n ν) = ProbabilityTheory.variance (ceU h) ν.toMeasure / n ∧
    (∫ x, d x ^ 2 ∂ceProduct n ν) ≤ ceBudget ν / n

def ceLogGapStatement : Prop :=
  ∀ u a : ℝ, 0 < u → 0 < a →
    |Real.log u - Real.log a| ≤ |u - a| * (u⁻¹ + a⁻¹)

def ceYoungStatement : Prop :=
  ∀ r d u a B b : ℝ, u⁻¹ ^ 2 ≤ B → a⁻¹ ^ 2 ≤ b →
    r * (|d| * (u⁻¹ + a⁻¹)) ≤ r ^ 2 * d ^ 2 + (B + b) / 2

def ceScaledLogStatement : Prop :=
  ∀ (n : ℕ) (h u a B b m z : ℝ), ceControls h u B m → ceControls h a b z →
    Real.sqrt n * |Real.log m - Real.log z| ≤ (n : ℝ) * (u - a) ^ 2 + (B + b) / 2

def ceDominateStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X → ℝ) (c : ℝ), Measurable f → Integrable g μ →
    (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ c + g x) →
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c + ∫ x, g x ∂μ

def ceIntegrateYoungStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n : ℕ), 0 < n → ∀ (F d B : X → ℝ) (z b : ℝ),
    Integrable F μ → Integrable (fun x => d x ^ 2) μ → Integrable B μ →
    (∫ x, d x ^ 2 ∂μ) ≤ b / n → (∫ x, B x ∂μ) = b →
    (∀ x, Real.sqrt n * |F x - z| ≤ (n : ℝ) * d x ^ 2 + (B x + b) / 2) →
    Integrable (fun x => |F x - z|) μ ∧
    (∫ x, |F x - z| ∂μ) ≤ 2 * b / Real.sqrt n

def ceLogMeasurableStatement : Prop :=
  ∀ (n : ℕ) (h : ℝ), Measurable (ceLog n h)

def ceAverageLog (n : ℕ) (h : ℝ) (ν : Law ℝ) : ℝ :=
  ∫ x, ceLog n h x ∂ceProduct n ν

def ceLimitLog (h : ℝ) (ν : Law ℝ) : ℝ := Real.log (coshMean h ν)

def ceError (n : ℕ) (h : ℝ) (ν : Law ℝ) : ℝ :=
  ∫ x, |ceLog n h x - ceLimitLog h ν| ∂ceProduct n ν

def ceFiberErrorStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ ν : Law ℝ, Integrable ceEnvelope ν.toMeasure → ∀ h : ℝ,
    Integrable (ceLog n h) (ceProduct n ν) ∧
    (0 ≤ ceAverageLog n h ν ∧ ceAverageLog n h ν ≤ terminal h + ceBudget ν) ∧
    Integrable (fun x => |ceLog n h x - ceLimitLog h ν|) (ceProduct n ν) ∧
    ceError n h ν ≤ 2 * ceBudget ν / Real.sqrt n

end Parisi
