module
public import Parisi.MomentBound.Statements.Transfer

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts Filter

def MbAuxiliaryStatement : Prop :=
  OddIterationStatement → LocalChainStatement → AuxLevelStatement →
  AuxKernelStatement → GeometryStatement →
  ∀ p : Parameters, ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ d : Dim in atTop, ∀ (L : Side) (m : ℕ),
    momentRange d m → mbPinRange d m ∧
      mbM p d L .auxiliary m ≤ mbCost J m * mbFloor d m

def MbNeighborsStatement : Prop :=
  ∀ p : Parameters, ∃ I : ℝ, 0 ≤ I ∧ ∀ᶠ d : Dim in atTop, ∀ (L : Side) (m : ℕ),
    momentRange d m → ∀ i, mbM p d L i m ≤ mbCost I m * mbFloor d m

end Parisi
