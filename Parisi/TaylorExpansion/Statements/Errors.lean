module
public import Parisi.TaylorExpansion.Statements.Evaluation

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def tayFreeError (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (C : ℝ) (i : System), oddTail p C d L i →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L) (F : Field d L)
      (P : Form d L) (W : TayWords), oriented N m n v R b s → FieldFirst n F →
    tayEndpoint p d L n m W → (∀ σ y, P.value σ y = tayPoly W (y+b) s σ) →
    |exchange p i ∅ N F b s - tayMain p i ∅ N F P| ≤ tailSize p C i F m n (len N.chain) R

def TayFreeErrorStatement : Prop :=
  ∀ p d L, taySlots d L → tayFreeError p d L

def tayMiss (B : Finset (Torus d L)) (N : Node d L) (F P : Form d L)
    (b s x y : Torus d L) : Test d L := fun σ =>
  if y+b ∈ shiftPins x B ∨ y+b+s ∈ shiftPins x B then
    interaction N F.value x y σ * (1 + P.value σ y) -
      oneSwap b s y (interaction N F.value x y) σ else 0

def taySigned (p : Parameters) (i : System) (B : Finset (Torus d L)) (n m : ℕ)
    (N : Node d L) (F : Form d L) (b s x y : Torus d L) (k : ℕ) : ℝ :=
  if y+b ∈ shiftPins x B ∨ y+b+s ∈ shiftPins x B then 0 else
    taylorTail p i m (y+b) s (fun σ => hits n k (shiftPins x B) σ * interaction N F.value x y σ)

def tayColumnSum (p : Parameters) (i : System) (B : Finset (Torus d L)) (N : Node d L)
    (F P : Form d L) (b s x y : Torus d L) : ℝ :=
  -expect p i (shiftPins x B) (fun σ => interaction N F.value x y σ * P.value σ y) -
    expect p i (shiftPins x B) (fun σ =>
      interaction N F.value x y σ - oneSwap b s y (interaction N F.value x y) σ) +
    expect p i (shiftPins x B) (tayMiss B N F P b s x y)

def TayColumnSumStatement : Prop :=
  ∀ p d L, tayLinear p d L → ∀ (i : System) (B : Finset (Torus d L)) (m n : ℕ)
    (N : Node d L) (F P : Form d L) (b s x y : Torus d L) (W : TayWords),
    s ≠ 0 → First n (interaction N F.value x y) → FieldFirst (n+4*m) P.value →
    tayEndpoint p d L n m W → (∀ σ y, P.value σ y = tayPoly W (y+b) s σ) →
    HasSum (fun k => bin n k * taySigned p i B n m N F b s x y k)
      (tayColumnSum p i B N F P b s x y)

def TaySignedMeanStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (f : Torus d L → Torus d L → ℕ → ℝ)
    (g : Torus d L → Torus d L → ℝ),
    (∀ x y, HasSum (fun k => bin n k * f x y k) (g x y)) →
    ∀ c : ℝ, Summable (fun k => bin n k * |mean (fun x => ∑ y, f x y k)|) →
      (∑' k, bin n k * |mean (fun x => ∑ y, f x y k)|) ≤ c →
      |mean (fun x => ∑ y, g x y)| ≤ c

def tayMissFirst (B : Finset (Torus d L)) (N : Node d L) (F P : Form d L)
    (b s : Torus d L) (q : ℕ) : Prop :=
  ∀ x y, First q (tayMiss B N F P b s x y)

def TayMissFirstStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (N : Node d L)
    (F P : Form d L) (b s : Torus d L) (n q : ℕ), n ≤ q →
    (∀ x y, First n (interaction N F.value x y)) → FieldFirst q P.value →
      tayMissFirst B N F P b s q ∧ FieldFirst q (tayBad B N F P b s)

def TayRestoreStatement : Prop :=
  ∀ p d L, tayLinear p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (N : Node d L) (F P : Form d L)
      (b s : Torus d L) (q : ℕ), tayMissFirst B N F P b s q →
      (∀ x y, First q (interaction N F.value x y)) → FieldFirst q P.value →
      mean (fun x => ∑ y, tayColumnSum p i B N F P b s x y) =
        tayMain p i B N F.value P - exchange p i B N F.value b s +
          tayAverage p i B (tayBad B N F P b s)

def TayCorrectMeanStatement : Prop :=
  ∀ p d L, taySlots d L → tayLinear p d L → tayStationary p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (q R : ℕ) (f : Field d L)
      (U : Form d L) (a : ℝ), FieldFirst q f → U.Valid q R →
    (∀ σ x, |f σ x - U.value σ x / d.val| ≤ a) →
      |tayAverage p i B f - expect p i B (fun σ => U.value σ 0) / d.val| ≤ a

def tayPinError (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (D : ℝ) (A : ℕ) (i : System), pinnedTail p D A d L i →
    ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L)
      (B : Finset (Torus d L)) (F P U : Form d L) (W : TayWords) (a : ℝ),
    orientedPin N A m n v R b s B F → tayEndpoint p d L n m W →
    P.Valid (n+4*m) (4*R+1) → (∀ σ y, P.value σ y = tayPoly W (y+b) s σ) →
    U.Valid (n+4*m) (8*R+4*m+3) →
    (∀ σ x, |tayBad B N F P b s σ x - U.value σ x / d.val| ≤ a) →
    |exchange p i B N F.value b s -
      (tayMain p i B N F.value P + expect p i B (fun σ => U.value σ 0) / d.val)| ≤
        budget d D m * eta d * hMoment p d L i m + a

def TayPinErrorStatement : Prop :=
  ∀ p d L, taySlots d L → tayLinear p d L → tayStationary p d L → tayPinError p d L

end Parisi
