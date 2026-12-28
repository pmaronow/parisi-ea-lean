module
public import Parisi.AuxKernel.Statements.Forest
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.EnrichedCGF

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
namespace Parisi
open Cascade Spatial Contracts

open OAI.IsingPerceptron

def akTag : (r : ℕ) → Branches r → LabeledLeaf r
  | 0, _ => PUnit.unit
  | r+1, α => (Nat.unpair (α 0), akTag r (Fin.tail α))

def akPack : (r : ℕ) → Forest r → LabeledTree r
  | 0, _ => PUnit.unit
  | r+1, ω => ((akSplit ω).1, fun j k => akPack r (akChildren (akSplit ω).2 j k))

def AKTagStatement : Prop :=
  ∀ r, Function.Bijective (akTag r)

def AKCloudStatement : Prop :=
  ∀ b : ℝ, (arrivals b).toMeasure =
    labeledPoissonLaw (intensityComponents (powerIntensity b))

def AKPackStepStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ) (b : ℕ → ℝ),
    (arrivals (m 0)).toMeasure = labeledPoissonLaw (intensityComponents (powerIntensity (b 0))) →
    MeasurePreserving (fun ω : Forest (r+1) => ((akSplit ω).1, akChildren (akSplit ω).2))
      (forestLaw m).toMeasure ((arrivals (m 0)).toMeasure.prod (akChildrenLaw (Fin.tail m))) →
    MeasurePreserving (akPack r) (forestLaw (Fin.tail m)).toMeasure
      (labeledCascadeLaw r (fun k => b (k+1))).toMeasure →
    MeasurePreserving (akPack (r+1)) (forestLaw m).toMeasure
      (labeledCascadeLaw (r+1) b).toMeasure

def AKPackLawStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (b : ℕ → ℝ), (∀ i, m i = b i.val) →
    MeasurePreserving (akPack r) (forestLaw m).toMeasure (labeledCascadeLaw r b).toMeasure

def AKPackMassStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r) (α : Branches r),
    leafMass m ω α = labeledLeafWeight r (akPack r ω) (akTag r α)

def AKTagWeightStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r),
    Function.Bijective (akTag r) →
    (∀ α, leafMass m ω α = labeledLeafWeight r (akPack r ω) (akTag r α)) →
    0 < totalMass m ω → totalMass m ω < ∞ →
    (∀ α, (weights m ω).toMeasure {α} = leafMass m ω α / totalMass m ω) →
    MeasurePreserving (akTag r) (weights m ω).toMeasure (labeledLeafLaw r (akPack r ω))

def AKWeightsMapStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    ∀ᵐ ω ∂(forestLaw m).toMeasure, MeasurePreserving (akTag r)
      (weights m ω).toMeasure (labeledLeafLaw r (akPack r ω))

def AKVertexMap (r : ℕ) : Prop :=
  ∃ e : AKChildIndex r ≃ ForestVertex r,
    ∀ (α : Branches r) (i : Fin r), e ⟨i, child α i⟩ = edgeAt r (akTag r α) i

def AKChildSplitStatement : Prop :=
  ∀ r : ℕ, ∃ e : AKChildIndex (r+1) ≃ ℕ × (ℕ × Option (AKChildIndex r)),
    ∀ α : Branches (r+1),
      e ⟨0, child α 0⟩ = ((Nat.unpair (α 0)).1, (Nat.unpair (α 0)).2, none) ∧
      ∀ i : Fin r, e ⟨i.succ, child α i.succ⟩ =
        ((Nat.unpair (α 0)).1, (Nat.unpair (α 0)).2, some ⟨i, child (Fin.tail α) i⟩)

def AKVertexStatement : Prop := ∀ r, AKVertexMap r

end Parisi
