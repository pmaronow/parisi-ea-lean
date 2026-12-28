module
public import Parisi.PinSeries.Statements.Boxes
public import Parisi.PinSeries.Statements.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Spatial Contracts

def PsProductIntegralStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : X × Y → ℝ) (c : ℝ),
    Measurable f → (∀ z, 0 ≤ f z) → Integrable g (μ.prod ν) →
    (∀ x, Integrable (fun y => f (x,y)) ν ∧
      (∫ y, f (x,y) ∂ν) ≤ c * ∫ y, g (x,y) ∂ν) →
    Integrable f (μ.prod ν) ∧ (∫ z, f z ∂μ.prod ν) ≤ c * ∫ z, g z ∂μ.prod ν

def PsAveragingStatement : Prop :=
  PsProductIntegralStatement → PsTestStatement →
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d : Dim) (L : Side) (G : X × Y → PsLaw d L) (C : ℝ) (B : Finset (Torus d L))
    (n : ℕ) (U : Test d L), First n U → (∀ σ, 0 ≤ U σ) →
    Measurable G → Measurable (fun z => pinned (G z) B) →
    (∀ x, psBounds ν (fun y => G (x,y)) C B n U) → psBounds (μ.prod ν) G C B n U

def PsPullbackStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F : X → Y), MeasurePreserving F μ ν →
    ∀ (d : Dim) (L : Side) (G : Y → PsLaw d L) (C : ℝ) (B : Finset (Torus d L))
      (n : ℕ) (U : Test d L), psBounds ν G C B n U → psBounds μ (G ∘ F) C B n U

def PsSectionStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L),
    ValidProfile K → (∀ x, (∑ y, K x y) = 1) →
    ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    First n U → (∀ σ, 0 ≤ U σ) → ∀ (r : ℕ) (w : Law (Leaves d)),
      psBounds (iid (PsCoord d L r)).toMeasure (fun z => psCut p K i r (w,z)) (psC p) B n U

def PsBoxComparisonStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L),
    ValidProfile K → (∀ x, (∑ y, K x y) = 1) →
    ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ) (U : Test d L),
    First n U → (∀ σ, 0 ≤ U σ) → ∀ r : ℕ,
      psBounds (ambient d L) (psCut p K i r ∘ psSplit r) (psC p) B n U

end Parisi
