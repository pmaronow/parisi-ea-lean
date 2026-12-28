module
public import Parisi.ScalarSmoothing.Statements.Terminal

@[expose] public section
open MeasureTheory Set
namespace Parisi.ScalarSmoothing
open Cascade

def GridCellStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (q : UnitQ) (xs : List UnitQ),
    SpinGlass.gridValue p.t ν (((q :: xs).map Subtype.val) ++ [1]) =
      smooth (ν.toMeasure.real (Iic q)) (p.t * ((xs.map Subtype.val).headD 1 - q.val))
        (SpinGlass.gridValue p.t ν (xs.map Subtype.val ++ [1]))

def CellAdapterStatement : Prop :=
  BranchStatement → GridCellStatement

def GridFoldStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (xs : List UnitQ),
    xs.foldr (fun (q : UnitQ) (z : ℝ × (ℝ → ℝ)) =>
        (q.val, smooth (ν.toMeasure.real (Iic q)) (p.t * (z.1 - q.val)) z.2))
      (1, terminal) =
    ((xs.map Subtype.val).headD 1, SpinGlass.gridValue p.t ν (xs.map Subtype.val ++ [1]))

def GridAgreementStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (xs : List UnitQ),
    gridPhi p ν xs = smooth 0 (p.t * (xs.map Subtype.val).headD 1)
      (SpinGlass.gridValue p.t ν (xs.map Subtype.val ++ [1]))

def InsertStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (pre : List UnitQ) (q r : UnitQ) (xs : List UnitQ),
    q ≤ r → (∀ b ∈ xs, r ≤ b) → ν.toMeasure (Ioc q r) = 0 →
    gridPhi p ν (pre ++ q :: r :: xs) = gridPhi p ν (pre ++ q :: xs)

def InsertAdapterStatement : Prop :=
  GridAgreementStatement → InsertStatement

def LeadingStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r : UnitQ) (xs : List UnitQ),
    (∀ b ∈ xs, r ≤ b) → ν.toMeasure (Iic r) = 0 →
    gridPhi p ν (r :: xs) = gridPhi p ν xs

def LeadingAdapterStatement : Prop :=
  GridAgreementStatement → GridCellStatement → SemigroupStatement → LeadingStatement

def LastOneStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (xs : List UnitQ) (b : UnitQ),
    b.val = 1 → gridPhi p ν (xs ++ [b]) = gridPhi p ν xs

def AdjacentStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (pre : List UnitQ) (q r u : UnitQ) (xs : List UnitQ),
    q ≤ r → r ≤ u → (∀ b ∈ xs, u ≤ b) → ν.toMeasure (Ioc q u) = 0 →
    gridPhi p ν (pre ++ q :: r :: u :: xs) = gridPhi p ν (pre ++ q :: xs)

def TwoLeadingStatement : Prop :=
  ∀ (p : Parameters) (ν : OrderLaw) (r u : UnitQ) (xs : List UnitQ),
    r ≤ u → (∀ b ∈ xs, u ≤ b) → ν.toMeasure (Iic u) = 0 →
    gridPhi p ν (r :: u :: xs) = gridPhi p ν xs

def GridFactsStatement : Prop :=
  GridAgreementStatement ∧ InsertStatement ∧ LeadingStatement ∧ LastOneStatement ∧
    AdjacentStatement ∧ TwoLeadingStatement

end Parisi.ScalarSmoothing
