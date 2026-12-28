module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Parisi
open Local

def GaussianScalarSquareStatement : Prop :=
  ∀ v : ℝ≥0, Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) ∧
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ)

def GaussianSquarePullbackStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (ν : Measure ℝ),
    Measurable X → μ.map X = ν → Integrable (fun x : ℝ => x ^ 2) ν →
    Integrable (fun z => X z ^ 2) μ ∧ (∫ z, X z ^ 2 ∂μ) = ∫ x, x ^ 2 ∂ν

def GaussianSquareMomentStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ),
    Integrable (fun z => lin a z ^ 2) (iid I).toMeasure ∧
    (∫ z, lin a z ^ 2 ∂(iid I).toMeasure) = sqNorm a

def GaussianLinAddStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a b : I → ℝ),
    lin (a + b) = fun z => lin a z + lin b z

def GaussianPolarizeIntegralStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ),
    Integrable (fun z => X z ^ 2) μ → Integrable (fun z => Y z ^ 2) μ →
    Integrable (fun z => (X z + Y z) ^ 2) μ →
    Integrable (fun z => X z * Y z) μ ∧
    (∫ z, X z * Y z ∂μ) =
      ((∫ z, (X z + Y z) ^ 2 ∂μ) - (∫ z, X z ^ 2 ∂μ) - (∫ z, Y z ^ 2 ∂μ)) / 2

def GaussianPolarizeCoefficientsStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a b : I → ℝ),
    (sqNorm (a + b) - sqNorm a - sqNorm b) / 2 = lin a b

def GaussianMixedMomentStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a b : I → ℝ),
    Integrable (fun z => lin a z * lin b z) (iid I).toMeasure ∧
    (∫ z, lin a z * lin b z ∂(iid I).toMeasure) = lin a b

end Parisi
