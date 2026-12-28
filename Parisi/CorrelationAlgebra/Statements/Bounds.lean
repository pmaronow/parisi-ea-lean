module
public import Parisi.Model.Public
public import Mathlib.Probability.Moments.Variance

@[expose] public section
namespace Parisi
open MeasureTheory

def corrAlgCovarianceStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Law Ω) (X Y : Ω → ℝ),
    MemLp X 2 μ.toMeasure → MemLp Y 2 μ.toMeasure →
    ProbabilityTheory.covariance X Y μ.toMeasure ^ 2 ≤
      ProbabilityTheory.variance X μ.toMeasure * ProbabilityTheory.variance Y μ.toMeasure

def corrAlgSpinVarianceStatement : Prop :=
  ∀ (V : Type) (G : Law (Spin V)) (x : V),
    let X := fun s : Spin V => sign (s x)
    MemLp X 2 G.toMeasure ∧
      ProbabilityTheory.variance X G.toMeasure = 1 - (∫ s, X s ∂G.toMeasure) ^ 2

def corrAlgUnitStatement : Prop :=
  ∀ (V : Type) (G : Law (Spin V)) (x y : V), truncated G x y ^ 2 ≤ 1

def corrAlgBoundStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (x y : V),
    Integrable (fun G => truncated G x y ^ 2) P.toMeasure →
    corrSq P x y ∈ Set.Icc (0 : ℝ) 1

end Parisi
