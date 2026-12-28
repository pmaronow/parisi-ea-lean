module

public import Parisi.Bands.Statements.Maps
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Parisi
open Contracts

def BandsNestedStatement : Prop :=
  ∀ hw : WeakLawsStatement,
    letI : BorelSpace (Law Signed) := (hw.1 Signed).1
    BorelSpace (Law (Law Signed)) ∧
    ∀ k : ℕ, BorelSpace (Fin k → Law Signed) ∧ CompactSpace (Fin k → Law Signed) ∧
      BorelSpace (Law (Fin k → Law Signed))

def BandsRepeatStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Countable V] (A : Window V) (P : Ensemble V),
    Measurable (fun (G : Law (Spin V)) (_ : Fin 2) => conditional A G) ∧
    ∀ O : Set (Law Signed), MeasurableSet O →
      (conditionalJoint (fun _ : Fin 2 => A) P).toMeasure.real
        {z | z 0 ∈ O ∧ z 1 ∈ O} =
      P.toMeasure.real {G | conditional A G ∈ O}

def BandsEmptyStatement : Prop :=
  ∀ (k : ℕ) (j : Fin 0 → Fin k) (f : Fin 0 → C(Signed, ℝ))
    (M : Fin k → Law Signed), evalProduct j f M = 1

end Parisi
