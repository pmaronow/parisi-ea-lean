module

public import Parisi.Core.Limits

@[expose] public section
open Filter Topology
namespace Parisi

def scalesFirstSideStatement : Prop :=
  ∀ a : ℝ, IsEmpty (smallSides 1 a)

def scalesProductStatement : Prop :=
  ∀ d a b, scale d a * scale d b = scale d (a + b)

def scalesPowerStatement : Prop :=
  ∀ d a, scale d a ^ d.val = Real.exp (a * (d.val : ℝ) * logScale d)

def scalesLogTopStatement : Prop :=
  Tendsto (fun d : Dim => Real.log d.val) atTop atTop

def scalesTopStatement : Prop :=
  ∀ a : ℝ, 0 < a → Tendsto (fun d => scale d a) atTop atTop

def scalesLogRatioStatement : Prop :=
  ∀ (d : Dim) (a C : ℝ), 0 < Real.log d.val →
    Real.log (Real.rpow d.val C / scale d a) =
      Real.log d.val * (C - a * Real.rpow (Real.log d.val) (1 / 20))

def scalesDriftStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ C : ℝ, ∀ᶠ x : ℝ in atTop,
    x * (C - a * Real.rpow x (1 / 20)) ≤ -x

def scalesLogBoundStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ C : ℝ, ∀ᶠ d : Dim in atTop,
    Real.log (Real.rpow d.val C / scale d a) ≤ -Real.log d.val

def scalesRatioStatement : Prop :=
  ∀ a : ℝ, 0 < a → ∀ C : ℝ,
    Tendsto (fun d : Dim => Real.rpow d.val C / scale d a) atTop (𝓝 0)

def scalesGrowthStatement : Prop :=
  scalesProductStatement ∧ scalesTopStatement ∧ scalesRatioStatement

end Parisi
