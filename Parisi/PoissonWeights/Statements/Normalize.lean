module
public import Parisi.Cascade.Defs

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Parisi.PoissonWeights
open Cascade

def WeightAtomStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r) (α : Branches r),
    (weights m ω).toMeasure {α} =
      if totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞ then leafMass m ω α / totalMass m ω
      else (diracProba (fun _ : Fin r => 0)).toMeasure {α}

def CountableLawStatement : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (w : Ω → Law X),
    (∀ x, Measurable fun ω => (w ω).toMeasure {x}) → Measurable w

def AtomMeasurableStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (α : Branches r),
    Measurable (fun ω => leafMass m ω α) → Measurable (totalMass m) →
    Measurable (fun ω => if totalMass m ω ≠ 0 ∧ totalMass m ω ≠ ∞ then
      leafMass m ω α / totalMass m ω else (diracProba (fun _ : Fin r => 0)).toMeasure {α})

def MassMeasurableStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ),
    (∀ α, Measurable fun ω => leafMass m ω α) ∧ Measurable (totalMass m)

def NormalizeStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), Measurable (weights m) ∧
    ∀ ω, 0 < totalMass m ω → totalMass m ω < ∞ → ∀ α,
      (weights m ω).toMeasure {α} = leafMass m ω α / totalMass m ω

end Parisi.PoissonWeights
