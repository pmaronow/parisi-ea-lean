module
public import Parisi.AuxPath.Statements.Aggregate
public import Parisi.AuxPath.Statements.Project
public import Parisi.AuxPath.Statements.Sampling

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Spatial AuxPath Contracts

def auxPathRegularityStatement : Prop :=
  GaussianStatement → ∀ (p : Parameters) (d : Dim) (L : Side),
    (∀ s ∈ Icc (0:ℝ) 1, ∀ σ : Cube d L,
      ContDiff ℝ ∞ (potential p s σ) ∧
      (∀ z v : Inputs d L → ℝ, (∑ i, v i ^ 2) ≤
        deriv (deriv (fun t : ℝ => potential p s σ (z + t • v))) 0) ∧
      Integrable (fun z => Real.exp (pathLog p s z σ)) (iid (Inputs d L)).toMeasure) ∧
    (∀ k ≤ depth d, ∀ z : Inputs d L → ℝ, ContDiff ℝ ∞ (levelFun p z 1 k)) ∧
    analytic d L

def auxPathTransportStatement : Prop :=
  GaussianStatement → AuxKernelStatement → (∀ (d : Dim) (L : Side), analytic d L) →
    auxPathIPLogStatement ∧ auxPathIPDerivativeStatement

end Parisi
