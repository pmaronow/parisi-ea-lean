module
public import Parisi.WeightedInterpolation.Statements.Comparison
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Parisi.WeightedInterpolation
open Parisi.Cascade

def PadFactorStatement : Prop :=
  ∀ (S : Type) [Fintype S] (R : S → S → ℝ),
    ∃ U : Factor S (Fintype.card S), ∀ i j, gram U i j = ∑ k, R i k * R j k

def PaddedRealizationStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Matrix S S ℝ), A.PosSemidef →
    ∃ U : Factor S (Fintype.card S), gram U = A

def FactorLawStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (n : ℕ) (U : Factor S n),
    Measurable (field U) ∧ Measurable (fun y : EuclideanSpace ℝ S => fun i => y i) ∧
    (normal n).map (field U) =
      (multivariateGaussian 0 (gram U)).map (fun y i => y i)

def MarginalsStatement : Prop :=
  ∀ (S : Type) [Fintype S] (w : S → ℝ) (n : ℕ) (U V : Factor S n),
    Integrable (path w U V 1) (joint n) → Integrable (path w U V 0) (joint n) →
      Integrable (fun g => logZ w (field U g)) (normal n) ∧
      Integrable (fun g => logZ w (field V g)) (normal n) ∧
      expectation w U V 1 = (∫ g, logZ w (field U g) ∂normal n) ∧
      expectation w U V 0 = (∫ g, logZ w (field V g) ∂normal n)

def ImageTransportStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (w : S → ℝ), Continuous (logZ w) →
    ∀ (n : ℕ) (U : Factor S n), Measurable (field U) →
      Measurable (fun y : EuclideanSpace ℝ S => fun i => y i) →
      (normal n).map (field U) = (multivariateGaussian 0 (gram U)).map (fun y i => y i) →
      Integrable (fun g => logZ w (field U g)) (normal n) →
      Integrable (fun y => logZ w (fun i => y i)) (multivariateGaussian 0 (gram U)) ∧
      (∫ g, logZ w (field U g) ∂normal n) = weightedLog w (gram U)

def EndpointsStatement : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] (w : S → ℝ), Weights w →
    ∀ (n : ℕ) (U V : Factor S n),
      expectation w U V 1 = weightedLog w (gram U) ∧
      expectation w U V 0 = weightedLog w (gram V)

end Parisi.WeightedInterpolation
