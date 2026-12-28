module
public import Parisi.AuxPath.Statements.IPIndex
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.EnrichedCGF

@[expose] public section
noncomputable section
open MeasureTheory OAI.IsingPerceptron
namespace Parisi
open Spatial

namespace AuxPath.IP

abbrev Spins (d : Dim) (L : Side) := Parisi.Spin (Torus d L)

def spinRef (d : Dim) (L : Side) : Law (Spins d L) := boltzmann (fun _ => 0)

variable {d : Dim} {L : Side}

def fixed (H : Energy d L) (x : Vec d L) : Energy d L :=
  fun σ => Real.log (Fintype.card (Spins d L) : ℝ) + (H σ + twist (fun _ => 1) x σ)

def stepEnergy (d : Dim) (L : Side) (s : ℝ) (y : Vec d L) : Energy d L :=
  twist (fun _ => s * Real.sqrt (delta d)) y

def energyLaw (d : Dim) (L : Side) (s : ℝ) : Law (Energy d L) :=
  (iid (Torus d L)).map (stepEnergy d L s)

abbrev EnergyCoord (d : Dim) (L : Side) :=
  LabeledTree (depth d) × (ForestVertex (depth d) → Energy d L)

def energyMap (d : Dim) (L : Side) (s : ℝ) (p : Coord d L) : EnergyCoord d L :=
  (p.1, fun v => stepEnergy d L s (p.2 v))

def coordLog (H : Energy d L) (s : ℝ) (p : Coord d L) : ℝ :=
  Real.log (∫ w, Real.exp (cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) w)
    ∂labeledSpinReference (depth d) (spinRef d L).toMeasure p.1)

def recValue (H : Energy d L) (s : ℝ) (j : ℕ) (x : Vec d L) : ℝ :=
  energyRecursion j (fun i => ipExponent d (depth d - j + i)) (fun _ => energyLaw d L s)
    (spinRef d L).toMeasure (fixed H x)

end AuxPath.IP
open AuxPath.IP

def auxPathIPMomentStatement : Prop :=
  Contracts.GaussianStatement → ∀ (d : Dim) (L : Side) (s : ℝ),
    Measurable (stepEnergy d L s) ∧ ExponentialNormMoments (energyLaw d L s).toMeasure

def auxPathIPImageStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s : ℝ), Measurable (stepEnergy d L s) →
    MeasurePreserving (energyMap d L s) (coordLaw d L)
      (cascadeCoordinateLaw (depth d) (ipExponent d) (fun _ => energyLaw d L s))

def auxPathIPDonorLogStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ),
    CascadeExponents (depth d) (ipExponent d) →
    ExponentialNormMoments (energyLaw d L s).toMeasure →
    MeasurePreserving (energyMap d L s) (coordLaw d L)
      (cascadeCoordinateLaw (depth d) (ipExponent d) (fun _ => energyLaw d L s)) →
    Integrable (coordLog H s) (coordLaw d L) ∧
    (∫ p, coordLog H s p ∂coordLaw d L) = recValue H s (depth d) 0

def auxPathIPUniformStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Energy d L) (x : Vec d L),
    (∫ σ, Real.exp (fixed H x σ) ∂(spinRef d L).toMeasure) =
      partition (fun σ => H σ + twist (fun _ => 1) x σ)

def auxPathIPAddStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ) (x y : Vec d L),
    fixed H x + stepEnergy d L s y =
      fixed H (fun a => x a + s * Real.sqrt (delta d) * y a)

def auxPathIPEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ) (p : Coord d L)
      (σ : Spins d L) (v : LabeledLeaf (depth d)),
    cascadeCoordinateEnergy (depth d) (fixed H 0) (energyMap d L s p) (σ,v) =
      fixed (fieldEnergy H s (coordZ p v)) 0 σ

def auxPathIPFubiniStatement : Prop :=
  auxPathIPUniformStatement → auxPathIPEnergyStatement →
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ),
    regular (coordLaw d L) coordK coordZ H s →
    coordLog H s =ᵐ[coordLaw d L] logMass coordK coordZ (base H s)

def auxPathIPRecursionStatement : Prop :=
  auxPathIPUniformStatement → auxPathIPAddStatement →
  ∀ (d : Dim) (L : Side) (H : Energy d L) (s : ℝ), Measurable (stepEnergy d L s) →
    ∀ j ≤ depth d, ∀ x : Vec d L, recValue H s j x = backward H s j x

end Parisi
