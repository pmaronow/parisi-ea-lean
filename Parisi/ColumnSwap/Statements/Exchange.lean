module
public import Parisi.ColumnSwap.Statements.Laws

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

namespace ColumnSwap
variable {d : Dim} {L : Side}

def testChange (N : Node d L) (F : Field d L) (b s : Torus d L) : Field d L :=
  fun σ => act (deltaMat F b s σ (column N.chain b s σ)) (N.input.value σ)

def exchRow (N : Node d L) (F : Field d L) (b s y : Torus d L) : Field d L :=
  fun σ x => interaction N F x y σ - oneSwap b s y (interaction N F x y) σ

def prodField (F G : Field d L) : Field d L := fun σ x => F σ x * G σ x

def shiftedOsc (F : Field d L) (s : Torus d L) : Field d L :=
  fun σ x => Real.sqrt (∑ y, (F σ x - swapTest y (y+s) (fun τ => F τ x) σ)^2)

end ColumnSwap
open ColumnSwap

def csPointStatement : Prop :=
  ∀ {d : Dim} {L : Side} (N : Node d L) (l : Kids d L) (F : Field d L) (b s : Torus d L),
    antisymmetric N.input b s → ∀ σ x,
    2 * prodField F (result N) σ x - (∑ y, exchRow N F b s y σ x) -
      prodField F (combine l) σ x =
      testChange N F b s σ x + prodField F (rest N l b s) σ x

def csChangeSlotsStatement : Prop :=
  csFormBoundStatement → csFirstMatrixStatement →
  ∀ {d : Dim} {L : Side} (N : Node d L) (r b s : Torus d L) (n v R : ℕ),
    N.OK r n v R → ∀ F : Field d L, FieldFirst n F →
      FieldFirst n (testChange N F b s) ∧ FieldFirst n (shiftedOsc F s)

def csCombinationSlotsStatement : Prop :=
  csFirstNodeStatement →
  ∀ {d : Dim} {L : Side} (l : Kids d L) (r : Torus d L) (n v R : ℕ),
    (∀ a ∈ l, a.2.OK r n v R) → FieldFirst n (combine l)

def csRestSlotsStatement : Prop :=
  csFormBoundStatement → csFirstMatrixStatement →
  ∀ {d : Dim} {L : Side} (N : Node d L) (l : Kids d L) (r b s : Torus d L) (n v R : ℕ),
    N.OK r n v R → FieldFirst n (combine l) → FieldFirst n (rest N l b s)

def csLinearStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (B : Finset (Torus d L)) (A C G H : Field d L) (X : Torus d L → Field d L),
      FieldFirst n A → FieldFirst n C → FieldFirst n G → FieldFirst n H →
      (∀ y, FieldFirst n (X y)) →
      (∀ σ x, 2 * A σ x - (∑ y, X y σ x) - C σ x = G σ x + H σ x) →
      2 * avg p i B A - mean (fun x => ∑ y, expect p i (shiftPins x B) (fun σ => X y σ x)) -
        avg p i B C = avg p i B G + avg p i B H

def csListEvalStatement : Prop :=
  csFirstNodeStatement → csCombinationSlotsStatement →
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (B : Finset (Torus d L)) (F : Field d L) (l : Kids d L) (r : Torus d L) (v R : ℕ),
      FieldFirst n F → (∀ a ∈ l, a.2.OK r n v R) →
      avg p i B (prodField F (combine l)) = evalList l (atNode p i B F)

def csSplitStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (N : Node d L) (m v R : ℕ) (b s : Torus d L) (l : Kids d L),
      oriented N m n v R b s → goodList N (b+b+s) m n v R l →
      FieldFirst n (rest N l b s) ∧
      ∀ (B : Finset (Torus d L)) (F : Field d L), FieldFirst n F →
        2 * atNode p i B F N - exchange p i B N F b s - evalList l (atNode p i B F) =
          avg p i B (testChange N F b s) + avg p i B (prodField F (rest N l b s))

def csRowOscStatement : Prop :=
  ∀ {d : Dim} {L : Side} (N : Node d L) (F : Field d L) (b s : Torus d L) (a : ℝ),
    (∀ σ, RowBound (column N.chain b s σ) a) → (∀ σ y, |N.input.value σ y| ≤ 1) →
    ∀ σ x, |testChange N F b s σ x| ≤ a * shiftedOsc F s σ x

def csOscMeanStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (F G : Field d L) (s : Torus d L) (a : ℝ), 0 ≤ a →
      FieldFirst n G → FieldFirst n (shiftedOsc F s) → FieldFirst n F →
      (∀ σ x, |G σ x| ≤ a * shiftedOsc F s σ x) →
      |avg p i ∅ G| ≤ a * osc p i F

def csOscBoundStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ},
    laws p i d L n → columnFacts d L →
    ∀ (N : Node d L) (m v R : ℕ) (b s : Torus d L), oriented N m n v R b s →
      ∀ F : Field d L, FieldFirst n F →
        |avg p i ∅ (testChange N F b s)| ≤ 3 * wRow d (len N.chain) * osc p i F

end Parisi
