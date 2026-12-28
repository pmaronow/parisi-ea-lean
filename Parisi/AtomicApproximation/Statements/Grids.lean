module
public import Parisi.Cascade.Data

@[expose] public section
open MeasureTheory Set
namespace Parisi.AtomicApproximation
open Cascade

def PositiveCarrierStatement : Prop :=
  ∀ ν : OrderLaw, finiteLaw ν → ∃ s : Finset UnitQ, s.Nonempty ∧
    (∀ x ∈ s, 0 < ν.toMeasure {x}) ∧ (∀ᵐ x ∂ν.toMeasure, x ∈ s)

def OrderedCarrierStatement : Prop :=
  ∀ s : Finset UnitQ, s.Nonempty → ∃ (r : ℕ) (q : Fin (r+1) → UnitQ),
    s.card = r + 1 ∧ StrictMono q ∧ range q = (s : Set UnitQ)

def GridExistenceStatement : Prop :=
  ∀ ν : OrderLaw, finiteLaw ν → ∃ (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q

def CdfGapStatement : Prop :=
  ∀ (ν : OrderLaw) (x y : UnitQ), x < y →
    ν.toMeasure.real (Iic x) + ν.toMeasure.real {y} ≤ ν.toMeasure.real (Iic y)

def TopMassStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), Monotone q →
    (∀ᵐ x ∂ν.toMeasure, x ∈ range q) → ν.toMeasure.real (Iic (q (Fin.last r))) = 1

def FullCdfStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    StrictMono (fun i => ν.toMeasure.real (Iic (q i))) ∧
    (∀ i, 0 < ν.toMeasure.real (Iic (q i))) ∧ ν.toMeasure.real (Iic (q (Fin.last r))) = 1

def GridLevelsStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    ValidLevels (levels ν q)

end Parisi.AtomicApproximation
