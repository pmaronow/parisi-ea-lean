module
public import Parisi.Cascade.Data
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ArraySynchronization

@[expose] public section
noncomputable section

open MeasureTheory OAI.IsingPerceptron
namespace Parisi.GramUniqueness
open Parisi.Cascade

def realArray (R : Arr) : RealArray := fun i j => (R i j : ℝ)

def clipBlock (n : ℕ) (b : Fin n → Fin n → ℝ) : Block 1 n :=
  fun i j => signed (b i j)

def RealArrayMeasurableStatement : Prop := Measurable realArray

def RealPairStatement : Prop :=
  ∀ P Q : Law Arr, P.map (fun R => R 0 1) = Q.map (fun R => R 0 1) →
    P.toMeasure.map (fun R => realArray R 0 1) =
      Q.toMeasure.map (fun R => realArray R 0 1)

def SymmetryDiagonalStatement : Prop :=
  ∀ P : Law Arr, UnitGG P →
    (∀ᵐ R ∂P.toMeasure, ∀ i j, realArray R i j = realArray R j i) ∧
    (∀ᵐ R ∂P.toMeasure, ∀ i, realArray R i i = 1)

def ClipBlockStatement : Prop :=
  Measurable realArray → ∀ n : ℕ, Measurable (clipBlock n) ∧
    ∀ P : Law Arr, (blockLaw realArray P.toMeasure n).map (clipBlock n) =
      P.toMeasure.map (block n)

def SignedReturnStatement : Prop :=
  ∀ (P Q : Law Arr) (n : ℕ),
    blockLaw realArray P.toMeasure n = blockLaw realArray Q.toMeasure n →
    P.toMeasure.map (block n) = Q.toMeasure.map (block n)

def TwoBlockStatement : Prop :=
  ∀ P Q : Law Arr, UnitGG P → UnitGG Q →
    P.map (fun R => R 0 1) = Q.map (fun R => R 0 1) →
    P.toMeasure.map (fun R => realArray R 0 1) =
      Q.toMeasure.map (fun R => realArray R 0 1) ∧
    P.toMeasure.map (block 2) = Q.toMeasure.map (block 2)

end Parisi.GramUniqueness
