module
public import Parisi.Cascade.Interface
public import Parisi.GramUniqueness.Statements.Transfer

@[expose] public section
noncomputable section
open MeasureTheory OAI.IsingPerceptron

namespace Parisi.GramUniqueness
open Parisi.Cascade Parisi.Contracts

def RealPivotStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → BorelGG P →
    HasGhirlandaGuerra realArray P.toMeasure

def IPInput (P : Law Arr) : Prop :=
  HasGhirlandaGuerra realArray P.toMeasure ∧
  (∀ᵐ R ∂P.toMeasure, ∀ i j, realArray R i j = realArray R j i) ∧
  (∀ᵐ R ∂P.toMeasure, IsUltrametricArray (realArray R)) ∧
  (∀ᵐ R ∂P.toMeasure, ∀ i, realArray R i i = 1)

def IPInputStatement : Prop :=
  GramDuplicationStatement → ∀ P : Law Arr, UnitGG P → IPInput P

def IPBlocksStatement : Prop :=
  Measurable realArray → ∀ P Q : Law Arr, IPInput P → IPInput Q →
    P.toMeasure.map (fun R => realArray R 0 1) =
      Q.toMeasure.map (fun R => realArray R 0 1) →
    ∀ n : ℕ, blockLaw realArray P.toMeasure n = blockLaw realArray Q.toMeasure n

def RealBlocksStatement : Prop :=
  GramDuplicationStatement →
    ∀ P Q : Law Arr, UnitGG P → UnitGG Q →
      P.map (fun R => R 0 1) = Q.map (fun R => R 0 1) →
      ∀ n : ℕ, blockLaw realArray P.toMeasure n = blockLaw realArray Q.toMeasure n

def AllBlocksStatement : Prop :=
  GramDuplicationStatement →
    ∀ P Q : Law Arr, UnitGG P → UnitGG Q →
      P.map (fun R => R 0 1) = Q.map (fun R => R 0 1) →
      ∀ n : ℕ, P.toMeasure.map (block n) = Q.toMeasure.map (block n)

end Parisi.GramUniqueness
