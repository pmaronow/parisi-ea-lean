module
public import Parisi.Model.Public

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Parisi.CascadeClassification

def hit (B : Set Signed) (j : ℕ) : Set Arr := {R | R 0 j ∈ B}

def jointMass (P : Law Arr) (n : ℕ) (A : Set (Block 1 n)) (B : Set Signed) (j : ℕ) : ℝ :=
  P.toMeasure.real (block n ⁻¹' A ∩ hit B j)

def PivotEvents (P : Law Arr) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (A : Set (Block 1 n)) (_ : MeasurableSet A)
      (B : Set Signed) (_ : MeasurableSet B),
    jointMass P n A B n =
      P.toMeasure.real (block n ⁻¹' A) * P.toMeasure.real (hit B 1) / n +
      (∑ j ∈ Finset.univ.erase (⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin n),
        jointMass P n A B j.val) / n

def PivotSumStatement : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (v : ℕ → ℝ) (c : ℝ),
    v n = c / n +
      (∑ j ∈ Finset.univ.erase (⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin n), v j.val) / n →
    (n : ℝ) * v n = c + ∑ j ∈ Finset.Ico 1 n, v j

def blockPair (n j : ℕ) (R : Arr) : Block 1 n × Signed := (block n R, R 0 j)

def ggLeft (P : Law Arr) (n : ℕ) : Measure (Block 1 n × Signed) :=
  (n : ℝ≥0∞) • P.toMeasure.map (blockPair n n)

def ggRight (P : Law Arr) (n : ℕ) : Measure (Block 1 n × Signed) :=
  (P.toMeasure.map (block n)).prod (P.toMeasure.map (fun R => R 0 1)) +
    ∑ j ∈ Finset.Ico 1 n, P.toMeasure.map (blockPair n j)

def BlockMapsStatement : Prop :=
  ∀ n : ℕ, Continuous (block (C := 1) n) ∧
    ∀ j : ℕ, Continuous (fun R : Arr => R 0 j) ∧ Continuous (blockPair n j)

def RectangleFormulaStatement : Prop :=
  BlockMapsStatement → ∀ (P : Law Arr) (n : ℕ), 2 ≤ n →
    IsFiniteMeasure (ggLeft P n) ∧ IsFiniteMeasure (ggRight P n) ∧
    ∀ (A : Set (Block 1 n)) (_ : MeasurableSet A) (B : Set Signed) (_ : MeasurableSet B),
      (ggLeft P n).real (A ×ˢ B) = n * jointMass P n A B n ∧
      (ggRight P n).real (A ×ˢ B) =
        P.toMeasure.real (block n ⁻¹' A) * P.toMeasure.real (hit B 1) +
          ∑ j ∈ Finset.Ico 1 n, jointMass P n A B j

def BalanceStatement : Prop :=
  ∀ P : Law Arr, PivotEvents P → ∀ n : ℕ, 2 ≤ n → ggLeft P n = ggRight P n

def BalanceTestStatement : Prop :=
  BlockMapsStatement → ∀ (P : Law Arr) (n : ℕ), 2 ≤ n →
    IsFiniteMeasure (ggLeft P n) → IsFiniteMeasure (ggRight P n) →
    ∀ (F : C(Block 1 n, ℝ)) (f : C(Signed, ℝ)),
      let g := fun w : Block 1 n × Signed => F w.1 * f w.2
      Integrable g (ggLeft P n) ∧ Integrable g (ggRight P n) ∧
      (∫ w, g w ∂ggLeft P n) =
        n * (∫ R, F (block n R) * f (R 0 n) ∂P.toMeasure) ∧
      (∫ w, g w ∂ggRight P n) =
        (∫ R, F (block n R) ∂P.toMeasure) * (∫ R, f (R 0 1) ∂P.toMeasure) +
        ∑ j ∈ Finset.Ico 1 n, ∫ R, F (block n R) * f (R 0 j) ∂P.toMeasure

def EventsToGGStatement : Prop := ∀ P : Law Arr, PivotEvents P → GG P

end Parisi.CascadeClassification
