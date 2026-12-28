module
public import Parisi.Cascade.Data
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace Parisi
open Parisi.Cascade Parisi.Contracts

def ceBlock (p : Parameters) (n : ℕ) {C : ℝ} (R : Overlaps C) : Measure (Fin n → ℝ) :=
  (blockNormal p R n).map (fun y => fun i : Fin n => y i)

abbrev ceProduct (n : ℕ) (ν : Law ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => ν.toMeasure

def ceBlockMeasurableStatement : Prop :=
  ∀ (p : Parameters) (n : ℕ) (C : ℝ), Measurable (ceBlock p n (C := C))

def ceProductMeasurableStatement : Prop :=
  ReplicasStatement → ∀ n : ℕ, Measurable (ceProduct n)

def ceBindStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (k : X → Measure Y), Measurable k →
    ∀ f : Y → ℝ, Measurable f → (∀ y, 0 ≤ f y) →
      (Integrable f (μ.bind k) ↔ (∀ᵐ x ∂μ, Integrable f (k x)) ∧
        Integrable (fun x => ∫ y, f y ∂k x) μ) ∧
      (Integrable f (μ.bind k) →
        (∫ y, f y ∂μ.bind k) = ∫ x, ∫ y, f y ∂k x ∂μ)

def ceTransferStatement : Prop :=
  ∀ (X Z Y : Type) [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure X) (ρ : Measure Z) (k : X → Measure Y) (l : Z → Measure Y),
    Measurable k → Measurable l → μ.bind k = ρ.bind l →
    ∀ f : Y → ℝ, Measurable f → (∀ y, 0 ≤ f y) →
      (∀ᵐ x ∂μ, Integrable f (k x)) → Integrable (fun x => ∫ y, f y ∂k x) μ →
      (∀ᵐ z ∂ρ, Integrable f (l z)) ∧ Integrable (fun z => ∫ y, f y ∂l z) ρ ∧
      (∫ z, ∫ y, f y ∂l z ∂ρ) = ∫ x, ∫ y, f y ∂k x ∂μ

def ceMeanMeasurableStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (k : X → Measure Y),
    Measurable k → ∀ f : Y → ℝ, Measurable f → Measurable (fun x => ∫ y, f y ∂k x)

def ceProjectionStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (ν : Measure ℝ) (e : X → ℝ),
    MeasurePreserving e μ ν → ∀ f : ℝ → ℝ, Measurable f →
      (Integrable (fun x => f (e x)) μ ↔ Integrable f ν) ∧
      (∫ x, f (e x) ∂μ) = ∫ y, f y ∂ν

end Parisi
