module
public import Parisi.Local.Analysis

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Parisi
open Local

def GaussianOneTransformStatement : Prop :=
  ∀ (v : ℝ≥0) (c : ℂ),
    Integrable (fun x : ℝ => Complex.exp (c * ↑x)) (gaussianReal 0 v) ∧
    complexMGF id (gaussianReal 0 v) c = Complex.exp (((v : ℝ) : ℂ) * c ^ 2 / 2)

def GaussianTransformStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℂ),
    Integrable (fun z : I → ℝ => Complex.exp (∑ i, a i * ↑(z i))) (iid I).toMeasure ∧
    (∫ z : I → ℝ, Complex.exp (∑ i, a i * ↑(z i)) ∂(iid I).toMeasure) =
      Complex.exp ((∑ i, a i ^ 2) / 2)

def GaussianLinMeasurableStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ), Measurable (lin a)

def GaussianVarianceCastStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ), ((sqNorm a).toNNReal : ℝ) = sqNorm a

def GaussianSquaredCoefficientsStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ) (c : ℂ),
    (∑ i, (c * ↑(a i)) ^ 2) = (sqNorm a : ℂ) * c ^ 2

def GaussianLinearTransformStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ) (c : ℂ),
    Integrable (fun z => Complex.exp (c * ↑(lin a z))) (iid I).toMeasure ∧
    Integrable (fun x : ℝ => Complex.exp (c * ↑x)) (gaussianReal 0 (sqNorm a).toNNReal) ∧
    complexMGF (lin a) (iid I).toMeasure c =
      complexMGF id (gaussianReal 0 (sqNorm a).toNNReal) c

def GaussianRealImageStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ),
    Measurable (lin a) ∧
    (iid I).toMeasure.map (lin a) = gaussianReal 0 (sqNorm a).toNNReal

end Parisi
