module

public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Contracts

def BandsSampleMapsStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Countable V] (k : ℕ) (A : Fin k → Window V),
    Measurable (replicas (X := Spin V)) ∧
    (∀ i, Measurable (fun σ : ℕ → Spin V => window (A i) σ 0 1)) ∧
    Measurable (fun (G : Law (Spin V)) i => conditional (A i) G)

def BandsMapTestStatement : Prop :=
  ∀ k : ℕ, BorelSpace (Fin k → Law Signed) → CompactSpace (Fin k → Law Signed) →
    ∀ (X : Type) [MeasurableSpace X] (P : Law X) (F : X → Fin k → Law Signed),
      Measurable F → ∀ f : C(Fin k → Law Signed, ℝ),
        Measurable f ∧ Integrable f (P.map F).toMeasure ∧
        Integrable (fun x => f (F x)) P.toMeasure ∧
        (∫ z, f z ∂(P.map F).toMeasure) = ∫ x, f (F x) ∂P.toMeasure

def BandsCylinderStatement : Prop :=
  ∀ (k : ℕ) (i : Fin k) (O : Set (Law Signed)), IsOpen O → MeasurableSet O →
    IsOpen {z : Fin k → Law Signed | z i ∈ O} ∧
    MeasurableSet {z : Fin k → Law Signed | z i ∈ O} ∧
    ∀ (X : Type) [MeasurableSpace X] (P : Law X) (F : X → Fin k → Law Signed),
      Measurable F → MeasurableSet {x | F x i ∈ O} ∧
        (P.map F).toMeasure.real {z | z i ∈ O} = P.toMeasure.real {x | F x i ∈ O}

def BandsDiagonalMapStatement : Prop :=
  ∀ k : ℕ, Measurable (fun (G : Law Signed) (_ : Fin k) => G)

def BandsTupleSpaceStatement : Prop :=
  WeakLawsStatement →
  ∀ k : ℕ, BorelSpace (Fin k → Law Signed) ∧ CompactSpace (Fin k → Law Signed)

end Parisi
