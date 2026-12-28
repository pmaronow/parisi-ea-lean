module
public import Parisi.Typical.Statements.Density

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Local

namespace Typical

def fill (n : ℕ) (A : Block 1 n) : Arr := fun i j =>
  if hi : i < n then
    if hj : j < n then A ⟨i,hi⟩ ⟨j,hj⟩ else signed 0
  else signed 0

def realContrast (n : ℕ) (f : C(Signed, ℝ)) (R : Arr) : ℝ :=
  n * f (R 0 n) - ∑ i ∈ Finset.Ico 1 n, f (R 0 i)

def asComplex (f : C(Signed, ℝ)) : C(Signed, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

def blocksAgree (P Q : Law Arr) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : C(Block 1 n, ℝ), lawTest F P = lawTest F Q

def realTests (P : Law Arr) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (F : C(Block 1 n, ℝ)) (f : C(Signed, ℝ)),
    (∫ R, F (block n R) * realContrast n f R ∂P.toMeasure) =
      lawTest F P * ∫ R, realContrast n f R ∂P.toMeasure

end Typical
open Typical

def TypicalRestoreStatement : Prop :=
  ∀ n : ℕ, ∃ A : C(Upper n, Block 1 n), ∀ R : Arr, Gram R →
    (∀ i, (R i i).val = 1) → A (upper n R) = block n R

def TypicalBlockLiftStatement : Prop :=
  ∀ (n : ℕ) (F : C(Block 1 n, ℝ)), ∃ g : C(Upper n, ℝ),
    ∀ P : Law Arr, unitGram P → (∀ᵐ R ∂P.toMeasure, g (upper n R) = F (block n R)) ∧
      upperMean P g = lawTest F P

def TypicalFillStatement : Prop :=
  (∀ n, Continuous (fill n) ∧ Continuous (block (C := 1) n)) ∧
  (∀ R : Arr, Tendsto (fun n => fill n (block n R)) atTop (𝓝 R))

def TypicalTruncLimitStatement : Prop :=
  TypicalFillStatement → ∀ (P : Law Arr) (f : C(Arr, ℝ)),
    Tendsto (fun n => ∫ R, f (fill n (block n R)) ∂P.toMeasure) atTop
      (𝓝 (∫ R, f R ∂P.toMeasure))

def TypicalDeterminationStatement : Prop :=
  ∀ P Q : Law Arr, blocksAgree P Q → P = Q

def TypicalRealCastStatement : Prop :=
  ∀ (n : ℕ) (f : C(Signed, ℝ)), Continuous (realContrast n f) ∧
    (∀ R, contrast n (asComplex f) R = (realContrast n f R : ℂ))

def TypicalUncenterStatement : Prop :=
  TypicalCovExpandStatement →
    ∀ (P : Law Arr) (G H : Arr → ℝ), Continuous G → Continuous H →
      cov P G (fun R => (H R : ℂ)) = 0 →
      (∫ R, G R * H R ∂P.toMeasure) =
        (∫ R, G R ∂P.toMeasure) * ∫ R, H R ∂P.toMeasure

def TypicalDenseStatement : Prop :=
  ∀ (p : Parameters) (P Q : Law Arr), unitGram P → unitGram Q → tested p P Q →
    blocksAgree P Q ∧ realTests Q

def TypicalExpandContrastStatement : Prop :=
  ∀ (P : Law Arr) (n : ℕ) (G : Arr → ℝ) (f : C(Signed, ℝ)), Continuous G →
    (∫ R, G R * realContrast n f R ∂P.toMeasure) =
      n * (∫ R, G R * f (R 0 n) ∂P.toMeasure) -
        ∑ j ∈ Finset.Ico 1 n, ∫ R, G R * f (R 0 j) ∂P.toMeasure

def TypicalPairEntryStatement : Prop :=
  ∀ (P : Law Arr), GramLaw P → ∀ (f : C(Signed, ℝ)) (j : ℕ), 1 ≤ j →
    (∫ R, f (R 0 j) ∂P.toMeasure) = ∫ R, f (R 0 1) ∂P.toMeasure

def TypicalContrastCountStatement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (m : ℕ → ℝ), (∀ j, 1 ≤ j → m j = m 1) →
    n * m n - (∑ j ∈ Finset.Ico 1 n, m j) = m 1

def TypicalContrastMeanStatement : Prop :=
  ∀ (P : Law Arr), GramLaw P → ∀ (n : ℕ), 2 ≤ n → ∀ f : C(Signed, ℝ),
    (∫ R, realContrast n f R ∂P.toMeasure) = ∫ R, f (R 0 1) ∂P.toMeasure

def TypicalGGStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → realTests P → GG P

def TypicalIdentifyStatement : Prop :=
  ∀ (p : Parameters) (P Q : Law Arr), unitGram P → unitGram Q → tested p P Q →
    P = Q ∧ GG Q

end Parisi
