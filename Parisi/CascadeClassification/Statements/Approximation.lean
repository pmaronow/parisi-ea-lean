module
public import Parisi.CascadeClassification.Statements.Events
public import Parisi.CascadeClassification.Statements.Graph
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.CascadeFreshMoments

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Parisi.CascadeClassification
open Cascade Contracts OAI.IsingPerceptron

def project (z : JointArray) : Arr := fun i j => (z (i,j)).1

def ProjectionStatement : Prop := Continuous project

def QuantileFor (ν : OrderLaw) (q : ℝ → ℝ) : Prop :=
  Monotone q ∧ (∀ u, q u ∈ Icc (0 : ℝ) 1) ∧
    unitUniform.map q = ν.toMeasure.map (fun t => t.val)

def QuantileStatement : Prop := ∀ ν : OrderLaw, ∃ q, QuantileFor ν q

def jointStep (q : ℝ → ℝ) (n : ℕ) : Law JointArray :=
  cascadeCompactLaw n (uniformExponent n) (uniformCellAverage q n)

def IsIPLimit (ν : OrderLaw) (μ : Law JointArray) : Prop :=
  ∃ q, QuantileFor ν q ∧ ∃ φ : ℕ → ℕ,
    StrictMono φ ∧ Tendsto (jointStep q ∘ φ) atTop (𝓝 μ)

def LimitExistsStatement : Prop := ∀ ν : OrderLaw, ∃ μ, IsIPLimit ν μ

def LimitEventsStatement : Prop :=
  BlockMapsStatement → ProjectionStatement →
    ∀ (ν : OrderLaw) (μ : Law JointArray), IsIPLimit ν μ → PivotEvents (μ.map project)

def MatrixGramStatement : Prop :=
  ∀ R : Arr, GramDiagonal 1 (fun i j => (R i j).val) → R ∈ unitArrays

def LimitGeometryStatement : Prop :=
  MatrixGramStatement → ∀ (ν : OrderLaw) (μ : Law JointArray), IsIPLimit ν μ →
    ∀ᵐ z ∂μ.toMeasure, project z ∈ unitArrays

def StepReindexStatement : Prop :=
  ∀ (ν : OrderLaw) (q : ℝ → ℝ), QuantileFor ν q → ∀ (n : ℕ) (e : Equiv.Perm ℕ),
    (jointStep q n).toMeasure.map (permuteJointArray e) = (jointStep q n).toMeasure

def LimitReindexStatement : Prop :=
  ∀ (ν : OrderLaw) (μ : Law JointArray), IsIPLimit ν μ → ∀ e : Equiv.Perm ℕ,
    μ.toMeasure.map (permuteJointArray e) = μ.toMeasure

def ProjectInvariantStatement : Prop :=
  ∀ (ν : OrderLaw) (μ : Law JointArray), IsIPLimit ν μ → ∀ e : Equiv.Perm ℕ,
    (μ.map project).map (fun R i j => R (e i) (e j)) = μ.map project

def LimitPairStatement : Prop :=
  BlockMapsStatement → ProjectionStatement →
    ∀ (ν : OrderLaw) (μ : Law JointArray), IsIPLimit ν μ →
      (μ.map project).map (fun R => R 0 1) = onSigned ν

def LimitCascadeStatement : Prop :=
  ∀ (ν : OrderLaw) (μ : Law JointArray), IsIPLimit ν μ → IsCascade ν (μ.map project)

def ApproximationStatement : Prop :=
  GramUniquenessStatement → ∀ ν : OrderLaw, (∃ μ, IsIPLimit ν μ) ∧
    ∀ μ, IsIPLimit ν μ → ∀ P, IsCascade ν P ↔ P = μ.map project

end Parisi.CascadeClassification
