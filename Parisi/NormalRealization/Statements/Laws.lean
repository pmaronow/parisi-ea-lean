module
public import Parisi.Core.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Parisi

def nrCanonicalStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    Measurable (fun (y : EuclideanSpace ℝ I) (i : I) => y i) ∧
    ∀ A : Matrix I I ℝ,
      (iid I).toMeasure.map (fun z i => ∑ j, CFC.sqrt A i j * z j) =
        (multivariateGaussian 0 A).map (fun y i => y i)

def nrJointActionStatement : Prop :=
  ∀ (I : Type) [Fintype I] (B : Matrix I I ℝ → I → I → ℝ),
    ContinuousOn B {A | A.PosSemidef} → Measurable B →
    let F := fun (p : Matrix I I ℝ × (I → ℝ)) i => ∑ j, B p.1 i j * p.2 j
    ContinuousOn F {p | p.1.PosSemidef} ∧ Measurable F

def nrEqualGramStatement : Prop :=
  ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] (B : I → J → ℝ) (D : I → K → ℝ),
    (∀ i k, (∑ j, B i j * B k j) = ∑ l, D i l * D k l) →
    Measurable (fun (z : J → ℝ) i => ∑ j, B i j * z j) ∧
    Measurable (fun (z : K → ℝ) i => ∑ j, D i j * z j) ∧
    (iid J).toMeasure.map (fun z i => ∑ j, B i j * z j) =
      (iid K).toMeasure.map (fun z i => ∑ j, D i j * z j)

def nrRectangularStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    Measurable (fun (y : EuclideanSpace ℝ I) (i : I) => y i) ∧
    ∀ (J : Type) [Fintype J] (A : Matrix I I ℝ) (B : I → J → ℝ),
      (∀ i k, (∑ j, B i j * B k j) = A i k) →
      A.PosSemidef ∧
      MeasurePreserving (fun (z : J → ℝ) i => ∑ j, B i j * z j) (iid J).toMeasure
        ((multivariateGaussian 0 A).map (fun y i => y i))

def nrSamplerStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    Measurable (fun A : Matrix I I ℝ =>
      (multivariateGaussian 0 A).map (fun y i => y i)) ∧
    ∃ B : Matrix I I ℝ → I → I → ℝ,
      ContinuousOn B {A | A.PosSemidef} ∧
      (∀ A : Matrix I I ℝ, A.PosSemidef → ∀ i k, (∑ j, B A i j * B A k j) = A i k) ∧
      let F := fun (p : Matrix I I ℝ × (I → ℝ)) i => ∑ j, B p.1 i j * p.2 j
      ContinuousOn F {p | p.1.PosSemidef} ∧ Measurable F ∧
      ∀ A : Matrix I I ℝ, A.PosSemidef →
        MeasurePreserving (fun z => F (A, z)) (iid I).toMeasure
          ((multivariateGaussian 0 A).map (fun y i => y i))

end Parisi
