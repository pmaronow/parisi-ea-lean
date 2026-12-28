module
public import Parisi.CascadeClassification.Statements.Graph

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.CascadeClassification
open Cascade Contracts

def UniqueFiberStatement : Prop :=
  GramUniquenessStatement → CascadeSamplesStatement → AtomicApproximationStatement →
    WeakLawsStatement → ∀ ν : OrderLaw, ∃! P, IsCascade ν P

def SelectionStatement : Prop :=
  GramUniquenessStatement → CascadeSamplesStatement → AtomicApproximationStatement →
    WeakLawsStatement → Targets.cascade_uniqueStatement

def SelectedGraphStatement : Prop :=
  Targets.cascade_uniqueStatement → Function.graph rpc = cascadeGraph

def ContinuityStatement : Prop :=
  WeakLawsStatement → Targets.cascade_uniqueStatement → Continuous rpc ∧ Measurable rpc

def clip01 (R : Arr) : UnitQ := projIcc 0 1 zero_le_one (R 0 1).val

def orderOf (P : Law Arr) : OrderLaw := P.map clip01

def MarginalMapsStatement : Prop :=
  WeakLawsStatement → Continuous clip01 ∧ Continuous embed ∧
    Continuous orderOf ∧ Measurable orderOf

def ReincludeStatement : Prop :=
  Continuous clip01 → Continuous embed →
    ∀ P : Law Arr, (∀ᵐ R ∂P.toMeasure, 0 ≤ (R 0 1).val) →
      P.map (fun R => R 0 1) = onSigned (orderOf P)

def ClipStatement : Prop :=
  WeakLawsStatement → GramDuplicationStatement →
    Continuous orderOf ∧ Measurable orderOf ∧ ∀ P, UnitGG P → IsCascade (orderOf P) P

def RepresentationStatement : Prop :=
  WeakLawsStatement → GramDuplicationStatement → Targets.cascade_uniqueStatement →
    ∀ P : Law Arr, UnitGG P → P = rpc (orderOf P)

def SampledStatement : Prop :=
  CascadeSamplesStatement → Targets.cascade_uniqueStatement →
    ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
      sampled (levels ν q) q = (rpc ν).toMeasure

end Parisi.CascadeClassification
