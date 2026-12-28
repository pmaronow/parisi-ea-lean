module
public import Parisi.ColumnSwap.Statements.Exchange
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial ColumnSwap Contracts

namespace ColumnSwap
variable {d : Dim} {L : Side}

def pinUpper (p : Parameters) (D : ℝ) (A : ℕ) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (B : Finset (Torus d L)) (m n : ℕ), regime d A m B.card n →
    ∀ U : Test d L, First n U → (∀ σ, 0 ≤ U σ) →
      expect p i B U ≤ budget d D m * expect p i ∅ U

def enlarged (A : ℕ) (D : ℝ) : ℝ := D + (A:ℝ) * (A+11)

def evalErr (p : Parameters) (i : System) (B : Finset (Torus d L)) (F W : Field d L) : ℝ :=
  avg p i B (prodField F W)

end ColumnSwap

def csJointCSStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (F W : Field d L), FieldFirst n F → FieldFirst n W →
      |evalErr p i ∅ F W| ≤ rms p i F * rms p i W

def csRmsBoundStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (W : Field d L) (a : ℝ), FieldFirst n W → 0 ≤ a → boundedSq a W →
      rms p i W ≤ a

def csAbsMeanStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (W : Field d L) (a : ℝ), FieldFirst n W → 0 ≤ a → boundedSq a W →
      avg p i ∅ (fun σ x => |W σ x|) ≤ a

def csPairErrorStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (F W : Field d L) (a : ℝ), FieldFirst n F → FieldFirst n W → 0 ≤ a → boundedSq a W →
      |evalErr p i ∅ F W| ≤ a * rms p i F

def csCompareStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (B : Finset (Torus d L)) (F W : Field d L) (t : ℝ), FieldFirst n F → FieldFirst n W →
    (∀ σ x, |F σ x| ≤ 1) →
    (∀ x, expect p i (shiftPins x B) (fun σ => |W σ x|) ≤
      t * expect p i ∅ (fun σ => |W σ x|)) →
    |evalErr p i B F W| ≤ t * avg p i ∅ (fun σ x => |W σ x|)

def csPinErrorStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ} {A : ℕ} {D : ℝ},
    laws p i d L n → pinUpper p D A d L →
    ∀ (B : Finset (Torus d L)) (F : Form d L) (W : Field d L) (m R : ℕ) (a : ℝ),
      regime d A m B.card n → F.Small n R → FieldFirst n W → 0 ≤ a → boundedSq a W →
      |evalErr p i B F.value W| ≤ budget d D m * a

def csAverageErrorStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ}, laws p i d L n →
    ∀ (B : Finset (Torus d L)) (G H : Field d L) (c a : ℝ), FieldFirst n G → FieldFirst n H →
    (∀ σ x, |G σ x - H σ x / c| ≤ a) → |avg p i B G - avg p i B H / c| ≤ a

def csOriginErrorStatement : Prop :=
  ∀ {p : Parameters} {i : System} {d : Dim} {L : Side} {n : ℕ},
    distOK d L → auxFacts p d L → laws p i d L n →
    ∀ (N : Node d L) (A m v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F U : Form d L), orientedPin N A m n v R b s B F → correctionOK N F b s m n v R U →
      |avg p i B (testChange N F.value b s) - expect p i B (fun σ => U.value σ 0) / d.val|
        ≤ err d L m v

def csLogCostStatement : Prop :=
  ∀ (d : Dim) (A m b n v R : ℕ), extended d A m b n v R →
    Real.log (2 * shortSize m v) ≤ ((A:ℝ) + 11) * m

def csBudgetStatement : Prop :=
  csLogCostStatement →
  ∀ (d : Dim) (A m b n v R : ℕ) (D : ℝ), 0 < D → extended d A m b n v R →
    (1 + budget d D m) * shortSize m v ≤ budget d (enlarged A D) m

def csListPinStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side}, distOK d L → SpectrumFacts d L → auxFacts p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (F : Form d L) (l : Kids d L)
      (r : Torus d L) (n v R S : ℕ), F.Valid n S → (∀ a ∈ l, a.2.OK r n v R) →
      evalList l (atNode p i B F.value) = evalList l (fun T => T.pin p i B F)

def csShortFactsStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side}, distOK d L → scalesOK d → chainFacts d L →
    auxFacts p d L → columnFacts d L → shortFacts p d L

def csPinEvalStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side} {A : ℕ} {D : ℝ},
    distOK d L → SpectrumFacts d L → auxFacts p d L → pinUpper p D A d L →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L) (l : Kids d L) (U : Form d L), orientedPin N A m n v R b s B F →
      goodList N (b+b+s) m n v R l → boundedSq (err d L m v) (rest N l b s) →
      correctionOK N F b s m n v R U → ∀ i,
      |2 * N.pin p i B F - exchange p i B N F.value b s -
        (Expansion.mk l [] U).pinnedAt p i B F| ≤ (1 + budget d D m) * err d L m v

def csShortPinFactsStatement : Prop :=
  ∀ {p : Parameters} {d : Dim} {L : Side} {A : ℕ} {D : ℝ}, 0 < D →
    distOK d L → scalesOK d → chainFacts d L → SpectrumFacts d L →
    auxFacts p d L → pinUpper p D A d L → shortPinFacts p (enlarged A D) A d L

end Parisi
