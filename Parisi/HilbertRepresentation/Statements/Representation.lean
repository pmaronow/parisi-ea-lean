module
public import Parisi.HilbertRepresentation.Statements.Triangle
public import Parisi.HilbertRepresentation.Statements.Sampling
public import Parisi.Vendor.DS.OverlapPaper.DSHilbertDirecting

@[expose] public section
noncomputable section
open MeasureTheory OverlapPaper
namespace Parisi

def HrBallEntriesStatement : Prop :=
  ∀ p : Law DSNormBall × (ℕ → DSNormBall),
    completeArray (ballOverlapArray p.2) = hrBallSample p

def HrDSAdapterStatement : Prop :=
  Measurable completeArray →
  ∀ P : Law Arr, (P.map hrUpper).toMeasure GramArrays = 1 →
    WeaklyExchangeableOverlapLaw (P.map hrUpper) →
    (P.map hrUpper).toMeasure.map completeArray = P.toMeasure.map hrEntries →
    ∃ Λ : Law (Law DSNormBall),
      (randomSamplingLaw Λ.toMeasure).map (fun p => completeArray (ballOverlapArray p.2)) =
        P.toMeasure.map hrEntries

def HrBallWitnessStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    ∃ Λ : Law (Law DSNormBall),
      (randomSamplingLaw Λ.toMeasure).map hrBallSample = P.toMeasure.map hrEntries

end Parisi
