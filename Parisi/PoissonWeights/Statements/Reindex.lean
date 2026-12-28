module
public import Parisi.PoissonWeights.Statements.Forest
public import Parisi.PoissonWeights.Statements.Normalize

@[expose] public section
noncomputable section
open MeasureTheory OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.PoissonWeights
open Cascade

def PathStepStatement : Prop :=
  ∀ (r : ℕ) (m : Fin (r+1) → ℝ) (ω : Forest (r+1)) (α : Branches (r+1)),
    leafMass m ω α = jump (rootCloud ω) (α 0) *
      leafMass (Fin.tail m) (below ω (Nat.unpair (α 0)).1 (Nat.unpair (α 0)).2) (Fin.tail α)

def PathStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r) (α : Branches r),
    leafMass m ω α = labeledLeafWeight r (pack r ω) (encode r α)

def TotalAdapterStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r),
    (∀ α, leafMass m ω α = labeledLeafWeight r (pack r ω) (encode r α)) →
    totalMass m ω = rawTreeTotal r (raw r ω)

def TotalStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r), totalMass m ω = rawTreeTotal r (raw r ω)

def LabeledAtomStatement : Prop :=
  ∀ (r : ℕ) (ω : Forest r), 0 < rawTreeTotal r (raw r ω) → rawTreeTotal r (raw r ω) < ∞ →
    ∀ α : Branches r, labeledLeafLaw r (pack r ω) {encode r α} =
      labeledLeafWeight r (pack r ω) (encode r α) / rawTreeTotal r (raw r ω)

def PushAtomsStatement : Prop :=
  ∀ (r : ℕ) (w : Law (Branches r)) (ω : Forest r),
    (∀ α, w.toMeasure {α} = labeledLeafLaw r (pack r ω) {encode r α}) →
    MeasurePreserving (encode r) w.toMeasure (labeledLeafLaw r (pack r ω))

def LeafLawStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (ω : Forest r), 0 < totalMass m ω → totalMass m ω < ∞ →
    MeasurePreserving (encode r) (weights m ω).toMeasure (labeledLeafLaw r (pack r ω))

def ReindexStatement : Prop :=
  PackLawStatement ∧ PackEquivStatement ∧ PathStatement ∧ TotalStatement ∧
    NormalizeStatement ∧ LeafLawStatement

def ForgetAdapterStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ) (b : ℕ → ℝ),
    MeasurePreserving (pack r) (forestLaw m).toMeasure (labeledCascadeLaw r b).toMeasure →
    MeasurePreserving (raw r) (forestLaw m).toMeasure (rawCascadeLaw r b).toMeasure

def RawLawStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ),
    MeasurePreserving (raw r) (forestLaw m).toMeasure (rawCascadeLaw r (pad m)).toMeasure

end Parisi.PoissonWeights
