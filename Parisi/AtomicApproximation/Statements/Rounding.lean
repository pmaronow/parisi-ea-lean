module
public import Parisi.Cascade.Data
public import Parisi.Core.Limits
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarTrialDensity

@[expose] public section
open MeasureTheory Filter Set Topology
namespace Parisi.AtomicApproximation
open Cascade SpinGlass

def RoundMapStatement : Prop :=
  ∀ n : ℕ, Measurable (roundScalarOverlap n) ∧
    (∀ x : UnitQ, x.val = 0 ∨ x.val = 1 → roundScalarOverlap n x = x) ∧
    ∀ x : UnitQ, 0 ≤ x.val - (roundScalarOverlap n x).val ∧
      x.val - (roundScalarOverlap n x).val < 1 / ((n : ℝ) + 1)

def CellCutStatement : Prop :=
  ∀ (n k : ℕ) (x : UnitQ),
    (roundScalarOverlap n x).val ≤ (k : ℝ) / ((n : ℝ) + 1) ↔
      x.val < ((k : ℝ) + 1) / ((n : ℝ) + 1)

def CellMassStatement : Prop :=
  ∀ (ν : OrderLaw) (n k : ℕ),
    (scalarTrialApproximation ν n).toMeasure
        {x : UnitQ | x.val ≤ (k : ℝ) / ((n : ℝ) + 1)} =
      ν.toMeasure {x : UnitQ | x.val < ((k : ℝ) + 1) / ((n : ℝ) + 1)}

def EndpointLawStatement : Prop :=
  ∀ ν : OrderLaw, (∀ᵐ x ∂ν.toMeasure, x.val = 0 ∨ x.val = 1) →
    ∀ n : ℕ, scalarTrialApproximation ν n = ν

def TrialGridStatement : Prop :=
  ∀ (ν : OrderLaw) (n : ℕ), (scalarTrialNodes n).head? = some 0 ∧
    (scalarTrialNodes n).getLast? = some 1 ∧ (scalarTrialNodes n).Pairwise (· < ·) ∧
    ∀ x ∈ (scalarTrialApproximation ν n).toMeasure.support, x.val ∈ scalarTrialNodes n

def TrialFiniteStatement : Prop :=
  ∀ (ν : OrderLaw) (n : ℕ), ∃ s : Finset UnitQ,
    (s : Set UnitQ) = (scalarTrialApproximation ν n).toMeasure.support ∧
    (∀ᵐ x ∂(scalarTrialApproximation ν n).toMeasure, x ∈ s)

def TrialTestsStatement : Prop :=
  ∀ ν : OrderLaw, WeakTests (fun d : Dim => scalarTrialApproximation ν d.val) ν

def RoundedApproximationStatement : Prop :=
  ∀ ν : OrderLaw,
    (∀ n : ℕ, ∃ s : Finset UnitQ, (∀ x ∈ s, x.val ∈ scalarTrialNodes n) ∧
      (∀ᵐ x ∂(scalarTrialApproximation ν n).toMeasure, x ∈ s)) ∧
    Tendsto (fun d : Dim => scalarTrialApproximation ν d.val) atTop (𝓝 ν)

def DensityStatement : Prop := Dense {ν : OrderLaw | finiteLaw ν}

end Parisi.AtomicApproximation
