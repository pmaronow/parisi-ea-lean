module
public import Parisi.Cascade.Data

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Parisi.PoissonWeights
open Cascade

def badCost (x : ℝ) : ℝ := if 0 < x then 0 else 1

def correctSlots (e : Cloud) : Prop :=
  ∀ n k : ℕ, if k < (e n).1 then
      0 < (e n).2 k ∧ jump e (Nat.pair n k) = ENNReal.ofReal ((e n).2 k)
    else jump e (Nat.pair n k) = 0

def SlotTestStatement : Prop :=
  Measurable badCost ∧ (∀ x, 0 ≤ badCost x) ∧
    ∀ a : ℝ, (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-badCost x)) ∂intensity a) = 0

def BadCountMeasurableStatement : Prop :=
  Measurable badCost → Measurable (cloudSum badCost)

def LaplaceOneStatement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Law Ω) (Z : Ω → ℝ≥0∞), Measurable Z →
    (∫⁻ x, expMinus (Z x) ∂μ.toMeasure) = 1 → ∀ᵐ x ∂μ.toMeasure, Z x = 0

def ReadSlotsStatement : Prop :=
  ∀ e : Cloud, cloudSum badCost e = 0 → correctSlots e

def CloudSlotsStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 → ∀ᵐ e ∂(arrivals a).toMeasure, correctSlots e

def ForestSlotsStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    ∀ᵐ ω ∂(forestLaw m).toMeasure, ∀ i β, correctSlots (ω i β)

end Parisi.PoissonWeights
