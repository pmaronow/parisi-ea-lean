module
public import Parisi.Local.Interface
public import Mathlib.Probability.Distributions.Gaussian.Basic

@[expose] public section
noncomputable section

namespace Parisi
open MeasureTheory ProbabilityTheory Contracts Local
open scoped ENNReal

def ChainingScalarStatement : Prop :=
  GaussianStatement → ∀ (J : Type) [Fintype J] (a : J → ℝ),
    Measurable (lin a) ∧ MemLp (lin a) 2 (iid J).toMeasure ∧
    Integrable (lin a) (iid J).toMeasure ∧ (∫ g, lin a g ∂(iid J).toMeasure) = 0

def ChainingIncrementStatement : Prop :=
  GaussianStatement → ∀ (J : Type) [Fintype J] (a b : J → ℝ),
    MemLp (lin (a - b)) 2 (iid J).toMeasure →
    MemLp (fun g => lin a g - lin b g) 2 (iid J).toMeasure ∧
    (∫ g, (lin a g - lin b g) ^ 2 ∂(iid J).toMeasure) = sqNorm (a - b)

def ChainingJointStatement : Prop :=
  GaussianStatement → ∀ (J I : Type) [Fintype J] [Fintype I] (a : I → J → ℝ),
    (∀ i, Measurable (lin (a i))) →
    Measurable (fun (g : J → ℝ) i => lin (a i) g) ∧
    IsGaussian ((iid J).toMeasure.map fun g i => lin (a i) g)

def ChainingCanonicalStatement : Prop :=
  GaussianStatement → ∀ (J I : Type) [Fintype J] [MetricSpace I] (a : I → J → ℝ),
    (∀ i j, dist i j ^ 2 = sqNorm (a i - a j)) →
    (edist : I → I → ℝ≥0∞) =
      fun i j => eLpNorm (fun g => lin (a i) g - lin (a j) g) 2 (iid J).toMeasure

def ChainingGaussianStatement : Prop :=
  GaussianStatement → ∀ (J I : Type) [Fintype J] [Fintype I] [MetricSpace I] (a : I → J → ℝ),
    (∀ i j, dist i j ^ 2 = sqNorm (a i - a j)) →
    (∀ i, Measurable (lin (a i))) ∧
    (∀ i, Integrable (lin (a i)) (iid J).toMeasure) ∧
    (∀ i, (∫ g, lin (a i) g ∂(iid J).toMeasure) = 0) ∧
    Measurable (fun (g : J → ℝ) i => lin (a i) g) ∧
    IsGaussian ((iid J).toMeasure.map fun g i => lin (a i) g) ∧
    (edist : I → I → ℝ≥0∞) =
      fun i j => eLpNorm (fun g => lin (a i) g - lin (a j) g) 2 (iid J).toMeasure

end Parisi
