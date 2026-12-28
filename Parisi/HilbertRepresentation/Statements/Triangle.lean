module
public import Parisi.Model.Public
public import Parisi.Vendor.DS.OverlapPaper.DSArrayPermutation

@[expose] public section
noncomputable section
open MeasureTheory OverlapPaper
namespace Parisi

def hrUpper (R : Arr) : OverlapArray := fun p => R p.val.1 p.val.2

def hrEntries (R : Arr) : ℕ → ℕ → ℝ := fun i j => (R i j).val

def HrProjectionStatement : Prop :=
  Measurable hrUpper ∧ Measurable hrEntries ∧ Measurable completeArray

def HrRestoreStatement : Prop :=
  ∀ R : Arr, Gram R → (∀ i, (R i i).val = 1) →
    completeArray (hrUpper R) = hrEntries R

def HrAERestoreStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    ∀ᵐ R ∂P.toMeasure, completeArray (hrUpper R) = hrEntries R

def HrMatrixStatement : Prop :=
  ∀ R : Arr, Gram R → ∀ n : ℕ,
    (Matrix.of (fun i j : Fin n => hrEntries R i.val j.val)).PosSemidef

def HrUpperSupportStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    (P.map hrUpper).toMeasure GramArrays = 1

def HrExchangeStatement : Prop :=
  Measurable hrUpper → ∀ P : Law Arr, GramLaw P →
    (∀ᵐ R ∂P.toMeasure, completeArray (hrUpper R) = hrEntries R) →
    WeaklyExchangeableOverlapLaw (P.map hrUpper)

def HrRoundTripStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    (P.map hrUpper).toMeasure.map completeArray = P.toMeasure.map hrEntries

def HrTriangleStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    (P.map hrUpper).toMeasure GramArrays = 1 ∧
    WeaklyExchangeableOverlapLaw (P.map hrUpper) ∧
    (P.map hrUpper).toMeasure.map completeArray = P.toMeasure.map hrEntries

end Parisi
