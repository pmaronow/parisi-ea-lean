module
public import Parisi.CavityEvaluation.Statements.Sample
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

def ceLimitMeasurableStatement : Prop :=
  ∀ h : ℝ, Measurable (coshMean h) ∧ Measurable (ceLimitLog h)

def ceErrorMeasurableStatement : Prop :=
  ∀ (n : ℕ) (h : ℝ), Measurable (ceProduct n) → Measurable (ceLog n h) →
    Measurable (ceLimitLog h) → Measurable (ceError n h)

def ceLimitDataStatement : Prop :=
  ∀ Q : Law (Law ℝ), (∀ᵐ ν ∂Q.toMeasure, Integrable ceEnvelope ν.toMeasure) →
    Integrable ceBudget Q.toMeasure → ∀ h : ℝ,
      (∀ᵐ ν ∂Q.toMeasure, ceGood h ν) ∧ Integrable (ceLimitLog h) Q.toMeasure

def ceIntegratedErrorStatement : Prop :=
  ∀ (Q : Law (Law ℝ)) (D : ℝ), (∀ᵐ ν ∂Q.toMeasure, Integrable ceEnvelope ν.toMeasure) →
    Integrable ceBudget Q.toMeasure → (∫ ν, ceBudget ν ∂Q.toMeasure) ≤ 2 * D →
    ∀ n : ℕ, 0 < n → ∀ h : ℝ,
      (∀ᵐ ν ∂Q.toMeasure, Integrable (ceLog n h) (ceProduct n ν)) ∧
      Integrable (ceAverageLog n h) Q.toMeasure ∧
      (∀ᵐ ν ∂Q.toMeasure, Integrable
        (fun x => |ceLog n h x - ceLimitLog h ν|) (ceProduct n ν)) ∧
      Integrable (ceError n h) Q.toMeasure ∧
      (∫ ν, ceError n h ν ∂Q.toMeasure) ≤ 4 * D / Real.sqrt n

def ceIntegratedGapStatement : Prop :=
  ∀ (Q : Law (Law ℝ)) (n : ℕ) (h : ℝ),
    (∀ᵐ ν ∂Q.toMeasure, Integrable (ceLog n h) (ceProduct n ν)) →
    Integrable (ceAverageLog n h) Q.toMeasure → Integrable (ceLimitLog h) Q.toMeasure →
    Integrable (ceError n h) Q.toMeasure →
      |(∫ ν, ceAverageLog n h ν ∂Q.toMeasure) - (∫ ν, ceLimitLog h ν ∂Q.toMeasure)| ≤
        ∫ ν, ceError n h ν ∂Q.toMeasure

def ceGaussianLog (n : ℕ) (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ceLog n h (fun i => y i)

def ceEuclideanProjectionStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (R : Overlaps C) (n : ℕ) (h : ℝ),
    Measurable (ceLog n h) →
    (Integrable (ceLog n h) (ceBlock p n R) ↔
      Integrable (ceGaussianLog n h) (blockNormal p R n)) ∧
    (∫ x, ceLog n h x ∂ceBlock p n R) = ∫ y, ceGaussianLog n h y ∂blockNormal p R n

def ceCavitySubstitutionStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)) (Q : Law (Law ℝ)),
    GaussianBlocks p P Q → ∀ n : ℕ, 0 < n → ∀ h : ℝ,
      (∀ᵐ ν ∂Q.toMeasure, Integrable (ceLog n h) (ceProduct n ν)) →
      Integrable (ceAverageLog n h) Q.toMeasure →
      (∀ᵐ R ∂P.toMeasure, Integrable (ceGaussianLog n h) (blockNormal p R n)) ∧
      Integrable (fun R => ∫ y, ceGaussianLog n h y ∂blockNormal p R n) P.toMeasure ∧
      cavityN p P n h = ∫ ν, ceAverageLog n h ν ∂Q.toMeasure

def ceEvaluationRateStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (P : Law (Overlaps C)) (Q : Law (Law ℝ)),
    GramLaw P → GaussianBlocks p P Q → ∀ h : ℝ,
      (∀ᵐ ν ∂Q.toMeasure, ceGood h ν) ∧ Integrable (ceLimitLog h) Q.toMeasure ∧
      ∀ n : ℕ, 0 < n →
        |cavityN p P n h - (∫ ν, ceLimitLog h ν ∂Q.toMeasure)| ≤
          4 * Real.exp (2 * p.t * C) / Real.sqrt n

def ceConvergenceStatement : Prop :=
  ∀ (f : ℕ → ℝ) (a K : ℝ), (∀ n : ℕ, 0 < n → |f n - a| ≤ K / Real.sqrt n) →
    Tendsto f atTop (𝓝 a)

end Parisi
