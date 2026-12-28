module
public import Parisi.Cascade.Interface
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi.CascadeClassification
open Cascade Contracts

def unitArrays : Set Arr := {R | Gram R ∧ ∀ i, (R i i).val = 1}

def cascadeGraph : Set (OrderLaw × Law Arr) := {z | IsCascade z.1 z.2}

def UnitClosedStatement : Prop := IsClosed unitArrays

def CarriedClosedStatement : Prop :=
  ∀ D : Set Arr, IsClosed D → IsClosed {P : Law Arr | ∀ᵐ R ∂P.toMeasure, R ∈ D}

def PermutationStatement : Prop :=
  ∀ e : Equiv.Perm ℕ, Continuous (fun R : Arr => fun i j => R (e i) (e j))

def InvariantClosedStatement : Prop :=
  IsClosed {P : Law Arr | ∀ e : Equiv.Perm ℕ, P.map (fun R i j => R (e i) (e j)) = P}

def LawTest (g : Arr → ℝ) : Prop :=
  Continuous g ∧ (∀ P : Law Arr, Integrable g P.toMeasure) ∧
    Continuous (fun P : Law Arr => ∫ R, g R ∂P.toMeasure)

def ObservablesStatement : Prop :=
  ∀ (n : ℕ) (F : C(Block 1 n, ℝ)) (f : C(Signed, ℝ)),
    LawTest (fun R => F (block n R)) ∧ LawTest (fun R => f (R 0 1)) ∧
    ∀ j : ℕ, LawTest (fun R => F (block n R) * f (R 0 j))

def GGClosedStatement : Prop := IsClosed {P : Law Arr | GG P}

def UnitLawClosedStatement : Prop := IsClosed {P : Law Arr | UnitGG P}

def PairClosedStatement : Prop :=
  WeakLawsStatement → IsClosed {z : OrderLaw × Law Arr |
    z.2.map (fun R => R 0 1) = onSigned z.1}

def CompactGraphStatement : Prop := WeakLawsStatement → IsCompact cascadeGraph

def FiniteWitnessStatement : Prop :=
  CascadeSamplesStatement → AtomicApproximationStatement →
    {ν | finiteLaw ν} ⊆ Prod.fst '' cascadeGraph

def ExistenceStatement : Prop :=
  CascadeSamplesStatement → AtomicApproximationStatement → WeakLawsStatement →
    ∀ ν : OrderLaw, ∃ P, IsCascade ν P

def SingleValuedStatement : Prop :=
  GramUniquenessStatement → ∀ (ν : OrderLaw) (P Q : Law Arr),
    IsCascade ν P → IsCascade ν Q → P = Q

end Parisi.CascadeClassification
