module
public import Parisi.GramDuplication.Statements.Pivot
public import Parisi.Vendor.IP.OAI.Probability.IsingPerceptron.ArrayGeometry

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory OAI.IsingPerceptron
namespace Parisi.GramDuplication
open Parisi.Cascade

def InclusionStatement : Prop := Measurable realArray

def BlockPSDStatement : Prop :=
  ∀ R : Arr, Gram R → ∀ n : ℕ, Matrix.PosSemidef (arrayBlock realArray n R)

def DiagonalStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    ∀ᵐ R ∂P.toMeasure, GramDiagonal 1 (realArray R)

def ExchangeStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → WeaklyExchangeable realArray P.toMeasure

def InjectionStatement : Prop :=
  ∀ P : Law Arr, WeaklyExchangeable realArray P.toMeasure →
    ∀ (n : ℕ) (g : Fin n → ℕ), Function.Injective g →
      IdentDistrib (arrayBlock realArray n)
        (fun (R : Arr) i j => realArray R (g i) (g j)) P.toMeasure P.toMeasure

def PairStatement : Prop :=
  ∀ P : Law Arr, UnitGG P → ∀ᵐ R ∂P.toMeasure, 0 ≤ (R 0 1).val

def TripleStatement : Prop :=
  ∀ P : Law Arr, UnitGG P →
    ∀ᵐ R ∂P.toMeasure, ∀ i j k, min (R i k).val (R j k).val ≤ (R i j).val

def SpreadStatement : Prop :=
  ∀ P : Law Arr,
    (∀ g : Fin 2 → ℕ, Function.Injective g →
      IdentDistrib (arrayBlock realArray 2)
        (fun (R : Arr) i j => realArray R (g i) (g j)) P.toMeasure P.toMeasure) →
    (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    (∀ᵐ R ∂P.toMeasure, 0 ≤ (R 0 1).val) →
    ∀ᵐ R ∂P.toMeasure, ∀ i j, 0 ≤ (R i j).val

def GeometryStatement : Prop :=
  ∀ P : Law Arr, UnitGG P →
    ∀ᵐ R ∂P.toMeasure, (∀ i j, 0 ≤ (R i j).val) ∧
      ∀ i j k, min (R i k).val (R j k).val ≤ (R i j).val

end Parisi.GramDuplication
