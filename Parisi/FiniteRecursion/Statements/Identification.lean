module
public import Parisi.FiniteRecursion.Statements.Evaluation
public import Parisi.FiniteRecursion.Statements.Rows
public import Parisi.FiniteRecursion.Statements.Scalar

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.FiniteRecursion
open Parisi.Cascade Parisi.Contracts

def AtomicValueStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : ℕ) (q : Grid r), AtomicGrid ν q →
    cavityI p (rpc ν) = initialValue p ν

end Parisi.FiniteRecursion
