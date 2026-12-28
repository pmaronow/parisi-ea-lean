module
public import Parisi.AuxKernel.Statements.Labels
public import Parisi.AuxKernel.Statements.Moments
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.PartitionPowLe

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

open OAI.IsingPerceptron

variable {d : Dim} {L : Side}

def akB (d : Dim) (n : ℕ) : ℝ := ((n : ℝ) + 1) / levels d

def akStepRef (a : Vec d L) : Law (Spin (Torus d L) → ℝ) :=
  (iid (Torus d L)).map (akStep a)

def AKStepCap (a : Vec d L) : Prop :=
  ∀ c : ℝ, Integrable (fun u => Real.exp (c * ‖u‖)) (akStepRef a).toMeasure

def AKEnvelopeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L), Measurable (akStep a) →
    (∀ σ, MeasurePreserving (fun z => akStep a z σ) (iid (Torus d L)).toMeasure
      (gaussianReal 0 (delta d * sizeSq a).toNNReal)) →
    AKStepCap a

def akSend (a : Vec d L) (e : AKChildIndex (depth d) ≃ ForestVertex (depth d))
    (z : AKMarks d L) (v : ForestVertex (depth d)) : Spin (Torus d L) → ℝ :=
  akStep a (z (e.symm v).1 (e.symm v).2)

def AKSendStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L), Measurable (akStep a) →
    ∀ e, MeasurePreserving (akSend a e) (akMarksLaw d L).toMeasure
      (Measure.infinitePi fun _ : ForestVertex (depth d) => (akStepRef a).toMeasure)

def AKIPCoupling (a : Vec d L) : Prop :=
  ∃ Ψ : Forest (depth d) × AKMarks d L →
      LabeledTree (depth d) × (ForestVertex (depth d) → Spin (Torus d L) → ℝ),
    MeasurePreserving Ψ (akRaw d L)
      (cascadeCoordinateLaw (depth d) (akB d) (fun _ => akStepRef a)) ∧
    ∀ᵐ q ∂akRaw d L,
      MeasurePreserving (akTag (depth d)) (akRealize q).1.toMeasure
        (labeledLeafLaw (depth d) (Ψ q).1) ∧
      ∀ (σ : Spin (Torus d L)) (α : Leaves d),
        twist a (leafField (akRealize q) α) σ =
          cascadeCoordinateEnergy (depth d) (fun _ => 0) (Ψ q) (σ, akTag (depth d) α)

def AKCouplingStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L), AKIPCoupling a

def AKCoordinateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L), ValidLevels (exponent d) →
    Measurable (akStep a) → AKStepCap a → AKIPCoupling a →
    ∀ᵐ p ∂akRaw d L, ∀ σ,
      Integrable (fun α => Real.exp (twist a (leafField (akRealize p) α) σ))
        (akRealize p).1.toMeasure

def AKIntegerStatement : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Law Y) (H : X × Y → ℝ) (v : ℝ≥0) (V : ℝ), Measurable H →
    (∀ s, MeasurePreserving (fun z => H (z,s)) μ (gaussianReal 0 v)) →
    (v : ℝ) ≤ V → ∀ n : ℕ,
      let Z := fun z => ∫ s, Real.exp (H (z,s)) ∂ν.toMeasure
      let C := Real.exp ((n : ℝ)^2 * V / 2)
      Integrable (fun z => Z z ^ n) μ ∧ Integrable (fun z => (Z z ^ n)⁻¹) μ ∧
      (∫ z, Z z ^ n ∂μ) ≤ C ∧ (∫ z, (Z z ^ n)⁻¹ ∂μ) ≤ C

def AKExtraMomentsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a : Vec d L) (V : ℝ), (↑(akV a).toNNReal : ℝ) ≤ V →
    ∀ (q : ℝ) (w : Law (Leaves d)) (σ : Spin (Torus d L)),
      AKBoundedMoment (akMarksLaw d L).toMeasure (fun z => extra a (w,z) σ) q (akBound V q)

end Parisi
