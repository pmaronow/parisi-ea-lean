module
public import Parisi.Cascade.Data
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.GramDuplication
open Parisi.Cascade

def test {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ A : ℝ, ∀ x, |f x| ≤ A

def joint (P : Law Arr) (n j : ℕ) : Measure (Block 1 n × Signed) :=
  P.toMeasure.map (fun R => (block n R, R 0 j))

def separate (P : Law Arr) (n : ℕ) : Measure (Block 1 n × Signed) :=
  (P.toMeasure.map (block n)).prod (P.toMeasure.map (fun R => R 0 1))

def fresh (P : Law Arr) (n : ℕ) : Measure (Block 1 n × Signed) :=
  ∑ _k ∈ Finset.range n, joint P n n

def mixture (P : Law Arr) (n : ℕ) : Measure (Block 1 n × Signed) :=
  separate P n + ∑ j ∈ Finset.Ico 1 n, joint P n j

def JointTestStatement : Prop :=
  ∀ (P : Law Arr) (n j : ℕ) (F : Block 1 n → ℝ) (f : Signed → ℝ), test F → test f →
    Measurable (fun R : Arr => (block n R, R 0 j)) ∧
    Integrable (fun z => F z.1 * f z.2) (joint P n j) ∧
    Integrable (fun R => F (block n R) * f (R 0 j)) P.toMeasure ∧
    (∫ z, F z.1 * f z.2 ∂joint P n j) = ∫ R, F (block n R) * f (R 0 j) ∂P.toMeasure

def SeparateTestStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ) (F : Block 1 n → ℝ) (f : Signed → ℝ), test F → test f →
    Measurable (block (C := 1) n) ∧ Measurable (fun R : Arr => R 0 1) ∧
    Integrable (fun R => F (block n R)) P.toMeasure ∧
    Integrable (fun R => f (R 0 1)) P.toMeasure ∧
    Integrable (fun z => F z.1 * f z.2) (separate P n) ∧
    (∫ z, F z.1 * f z.2 ∂separate P n) =
      (∫ R, F (block n R) ∂P.toMeasure) * (∫ R, f (R 0 1) ∂P.toMeasure)

def FiniteStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ), IsFiniteMeasure (fresh P n) ∧ IsFiniteMeasure (mixture P n)

def EvaluationStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ) (F : Block 1 n → ℝ) (f : Signed → ℝ), test F → test f →
    Integrable (fun z => F z.1 * f z.2) (fresh P n) ∧
    Integrable (fun z => F z.1 * f z.2) (mixture P n) ∧
    (∫ z, F z.1 * f z.2 ∂fresh P n) =
      n * (∫ R, F (block n R) * f (R 0 n) ∂P.toMeasure) ∧
    (∫ z, F z.1 * f z.2 ∂mixture P n) =
      (∫ R, F (block n R) ∂P.toMeasure) * (∫ R, f (R 0 1) ∂P.toMeasure) +
        ∑ j ∈ Finset.Ico 1 n, ∫ R, F (block n R) * f (R 0 j) ∂P.toMeasure

def BalanceStatement : Prop :=
  ∀ P : Law Arr, GG P → ∀ n : ℕ, 2 ≤ n → fresh P n = mixture P n

def ExtendStatement : Prop :=
  ∀ P : Law Arr, GG P → BorelGG P

end Parisi.GramDuplication
