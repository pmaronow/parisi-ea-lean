module
public import Parisi.CascadeSamples.Statements.Forest
public import Parisi.Cascade.Interface
public import Parisi.Core.Interface
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.SamplingIndependent

@[expose] public section
noncomputable section
open MeasureTheory Parisi.Cascade Parisi.Contracts OAI.IsingPerceptron
open scoped ENNReal
namespace Parisi.CascadeSamples

abbrev Draws (r : ℕ) := ℕ → LabeledLeaf r

def decode (r : ℕ) (σ : Draws r) : ℕ → Branches r := fun i => (label r).symm (σ i)

def readArray {r : ℕ} (q : Fin (r+1) → UnitQ) : Draws r → Arr :=
  leafArray q ∘ decode r

def drawLaw (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ) : Law Arr :=
  (cascadeReplicaLaw r b).toProbabilityMeasure.map (readArray q)

def SlotMassStatement : Prop :=
  ∀ (r : ℕ) (T : LabeledTree r), 0 < labeledLeafMass r T Set.univ →
    labeledLeafMass r T Set.univ < ∞ → ∀ α : Branches r,
    labeledLeafLaw r T {label r α} =
      labeledLeafWeight r T (label r α) / labeledLeafMass r T Set.univ

def DecodeLawStatement : Prop :=
  ∀ (r : ℕ) (T : LabeledTree r) (w : Law (Branches r)),
    (∀ α, labeledLeafLaw r T {label r α} = w.toMeasure {α}) →
    MeasurePreserving (label r).symm (labeledLeafLaw r T) w.toMeasure

def SingleStatement : Prop :=
  PoissonWeightsStatement → ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    ∀ᵐ ω ∂(forestLaw m).toMeasure,
      MeasurePreserving (label r).symm (labeledLeafLaw r (tree r ω)) (weights m ω).toMeasure

def ProductStatement : Prop :=
  ∀ (r : ℕ) (T : LabeledTree r) (w : Law (Branches r)),
    MeasurePreserving (label r).symm (labeledLeafLaw r T) w.toMeasure →
    MeasurePreserving (decode r) (Measure.infinitePi fun _ : ℕ => labeledLeafLaw r T)
      (replicas w).toMeasure

def ConditionalStatement : Prop :=
  PoissonWeightsStatement → ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    ∀ᵐ ω ∂(forestLaw m).toMeasure, MeasurePreserving (decode r)
      (Measure.infinitePi fun _ : ℕ => labeledLeafLaw r (tree r ω))
      (replicas (weights m ω)).toMeasure

def MixStatement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ),
    let m := truncateB r b
    MeasurePreserving (tree r) (forestLaw m).toMeasure (labeledCascadeLaw r b).toMeasure →
    Measurable (weights m) → Measurable (replicas (X := Branches r)) →
    (∀ᵐ ω ∂(forestLaw m).toMeasure, MeasurePreserving (decode r)
      (Measure.infinitePi fun _ : ℕ => labeledLeafLaw r (tree r ω))
      (replicas (weights m ω)).toMeasure) →
    MeasurePreserving (decode r) (cascadeReplicaLaw r b)
      ((weightLaw m).toMeasure.bind fun w => (replicas w).toMeasure)

def ReadableStatement : Prop :=
  ∀ (r : ℕ) (q : Fin (r+1) → UnitQ), Measurable (leafArray q)

def ReadoutStatement : Prop :=
  ∀ (r : ℕ) (W : Law (Law (Branches r))) (q : Fin (r+1) → UnitQ),
    Measurable (replicas (X := Branches r)) → Measurable (leafArray q) →
    Measurable (fun w : Law (Branches r) => (replicas w).toMeasure.map (leafArray q)) ∧
    (W.toMeasure.bind fun w => (replicas w).toMeasure).map (leafArray q) =
      W.toMeasure.bind fun w => (replicas w).toMeasure.map (leafArray q)

def SampledStatement : Prop :=
  PoissonWeightsStatement → ReplicasStatement →
    ∀ (r : ℕ) (b : ℕ → ℝ) (q : Fin (r+1) → UnitQ), ValidLevels (truncateB r b) →
    Measurable (readArray q) ∧
    Measurable (fun w : Law (Branches r) => (replicas w).toMeasure.map (leafArray q)) ∧
    (drawLaw r b q).toMeasure = sampled (truncateB r b) q

end Parisi.CascadeSamples
