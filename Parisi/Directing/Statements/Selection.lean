module
public import Parisi.Directing.Statements.Sampling
public import Parisi.Directing.Statements.Moments
public import Parisi.Cascade.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts

def DirRepresentedStatement : Prop :=
  ReplicasStatement → WeakLawsStatement →
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E] (P : Law Arr) (D : Law (Law E)),
    Represents P D → PairMoments P (directingPairs D)

def DirMeanStatement : Prop :=
  ∀ (ν : OrderLaw) (P : Law Arr) (Q : Law (Law Signed)),
    IsCascade ν P → PairMoments P Q → ∀ g : C(Signed, ℝ),
      (∫ q, ∫ x, g x ∂q.toMeasure ∂Q.toMeasure) = ∫ x, g x ∂(onSigned ν).toMeasure

def DirHilbertSpaceStatement : Prop :=
  SecondCountableTopology Hilbert ∧ BorelSpace Hilbert

def DirWitnessStatement : Prop :=
  HilbertRepresentationStatement → CascadeClassificationStatement →
  ReplicasStatement → WeakLawsStatement →
    ∀ ν : OrderLaw, ∃ D : Law (Law Hilbert),
      Represents (rpc ν) D ∧ PairMoments (rpc ν) (directingPairs D)

def DirSelectedStatement : Prop :=
  ∀ ν : OrderLaw, (∃! Q, PairMoments (rpc ν) Q) →
    PairMoments (rpc ν) (qLaw ν) ∧ ∀ Q, PairMoments (rpc ν) Q → Q = qLaw ν

end Parisi
