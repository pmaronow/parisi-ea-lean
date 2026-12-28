module

public import Parisi.Bands.Statements.Maps
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Parisi
open Contracts Main

def BandsJointTestsStatement : Prop :=
  WeakLawsStatement → ReplicasStatement →
  ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
    (k : ℕ) (A : ∀ d, Fin k → Window (S d)) (Q : Law (Law Signed)),
    Quenched P A Q →
    WeakTests (fun d => conditionalJoint (A d) (P d)) (diagLaw k Q) ∧
      ∀ f : C(Fin k → Law Signed, ℝ),
        Measurable f ∧ Integrable f (diagLaw k Q).toMeasure ∧
        (∀ d, Integrable f (conditionalJoint (A d) (P d)).toMeasure ∧
          Integrable (fun G => f (fun i => conditional (A d i) G)) (P d).toMeasure)

def BandsCoordinateStatement : Prop :=
  WeakLawsStatement →
  ∀ (Q : Law (Law Signed)) (O : Set (Law Signed)), IsOpen O → MeasurableSet O →
    ∀ b : ℝ, b < Q.toMeasure.real O →
    ∀ (k : ℕ) (R : Dim → Law (Fin k → Law Signed)), WeakTests R (diagLaw k Q) →
      ∀ i : Fin k, ∀ᶠ d in atTop, b ≤ (R d).toMeasure.real {z | z i ∈ O}

def BandsTransferStatement : Prop :=
  WeakLawsStatement → ReplicasStatement →
  ∀ (Q : Law (Law Signed)) (O : Set (Law Signed)), IsOpen O → MeasurableSet O →
    ∀ b : ℝ, b < Q.toMeasure.real O →
    ∀ (S : Dim → Type) [∀ d, Countable (S d)] (P : ∀ d, Ensemble (S d))
      (k : ℕ) (A : ∀ d, Fin k → Window (S d)), Quenched P A Q →
      ∀ i : Fin k, (∀ d, MeasurableSet {G | conditional (A d i) G ∈ O}) ∧
        ∀ᶠ d in atTop, b ≤ (P d).toMeasure.real {G | conditional (A d i) G ∈ O}

end Parisi
