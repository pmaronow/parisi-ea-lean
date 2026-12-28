module
public import Parisi.Spatial.Expansion
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

abbrev TayWord := List (ℕ × ℕ)
abbrev TayWords := List (ℝ × TayWord)

def tayWord (w : TayWord) (x s : Torus d L) (σ : Config d L) : ℝ :=
  (w.map fun a => pairScore x s σ a.1 a.2).prod

def tayPoly (W : TayWords) (x s : Torus d L) (σ : Config d L) : ℝ :=
  evalList W (fun w => tayWord w x s σ)

def tayWordsOK (C : ℝ) (n m : ℕ) (W : TayWords) : Prop :=
  mass W ≤ wordCost C n m ∧ ∀ a ∈ W, 0 < a.2.length ∧ a.2.length < 2*m ∧
    ∀ z ∈ a.2, z.1 < n+4*m ∧ z.2 < n+4*m ∧ z.1 ≠ z.2

def tayLinear (p : Parameters) (d : Dim) (L : Side) : Prop :=
  ∀ (i : System) (B : Finset (Torus d L)) (n : ℕ), ∃ E : Test d L →ₗ[ℝ] ℝ,
    (∀ U, First n U → E U = expect p i B U) ∧
    (∀ (U : Test d L) (c : ℝ), (∀ σ, |U σ| ≤ c) → |E U| ≤ c)

def tayStep (p : Parameters) (i : System) (B : Finset (Torus d L))
    (W : TayWords) (x s : Torus d L) (U : Test d L) : ℝ :=
  -expect p i B (fun σ => U σ * tayPoly W x s σ) -
    expect p i B (fun σ => U σ - swapTest x (x+s) U σ)

def tayEndpoint (p : Parameters) (d : Dim) (L : Side) (n m : ℕ) (W : TayWords) : Prop :=
  ∀ (i : System) (x s : Torus d L), s ≠ 0 → ∀ U : Test d L, First n U →
    taylorTail p i m x s U = tayStep p i ∅ W x s U ∧
    ∀ B : Finset (Torus d L), x ∉ B → x+s ∉ B →
      HasSum (fun k => bin n k * taylorTail p i m x s (fun σ => hits n k B σ * U σ))
        (tayStep p i B W x s U)

def TayJetsStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 4 ≤ m → 1 ≤ n →
    ∃ W : TayWords, tayWordsOK C n m W ∧
      ∀ (d : Dim) (L : Side) (c q : ℝ), scoreFacts p c d L →
        (∀ (i : System) (B : Finset (Torus d L)), pinLaw p q i B) →
        tayLinear p d L → tayEndpoint p d L n m W

def tayRep (n v R : ℕ) (c : ℝ) (f : Field d L) : Prop :=
  ∃ F : Form d L, F.Valid n R ∧ F.width ≤ v ∧ F.mass ≤ c ∧ F.value = f

def tayForms (d : Dim) (L : Side) : Prop :=
  (∀ (n v R n' v' R' : ℕ) (c c' : ℝ) (f : Field d L),
    tayRep n v R c f → n ≤ n' → v ≤ v' → R ≤ R' → c ≤ c' → tayRep n' v' R' c' f) ∧
  (∀ n : ℕ, tayRep n 0 0 1 (fun (_ : Config d L) _ => 1)) ∧
  (∀ n : ℕ, tayRep n 0 0 0 (fun (_ : Config d L) _ => 0)) ∧
  (∀ (n v R : ℕ) (c e : ℝ) (f g : Field d L), tayRep n v R c f → tayRep n v R e g →
    tayRep n v R (c+e) (fun σ x => f σ x + g σ x)) ∧
  (∀ (n v w R : ℕ) (c e : ℝ) (f g : Field d L), tayRep n v R c f → tayRep n w R e g →
    tayRep n (v+w) R (c*e) (fun σ x => f σ x * g σ x)) ∧
  (∀ (n v R : ℕ) (c a : ℝ) (f : Field d L), tayRep n v R c f →
    tayRep n v R (|a| * c) (fun σ x => a * f σ x)) ∧
  (∀ (n v R : ℕ) (c : ℝ) (f : Field d L) (h : Torus d L), tayRep n v R c f →
    tayRep n v (R + radius h) c (fun σ x => f σ (x+h))) ∧
  (∀ (n v R : ℕ) (c : ℝ) (f : Field d L) (h k : Torus d L), tayRep n v R c f →
    radius h ≤ R → radius k ≤ R →
    tayRep n v R c (fun σ x => swapTest (x+h) (x+k) (fun τ => f τ x) σ)) ∧
  ∀ (n v R : ℕ) (c : ℝ) (f : Field d L), tayRep n v R c f →
    ∀ σ x, |f σ x| ≤ c

def tayOutput (E : Expansion d L) : Field d L := fun σ x =>
  evalList E.children (fun N => applyChain N.chain N.input.value σ x) +
  evalList E.signals (fun a => applyChain a.chain a.shift.field σ x)

def tayLocal (C : ℝ) (n m R : ℕ) (P : Form d L) : Prop :=
  P.Valid (n+4*m) (4*R+1) ∧ P.width ≤ 4*m ∧ P.mass ≤ wordCost C n m

def TayGrowthStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), SpectrumFacts d L → chainFacts d L →
    tayForms d L → ∀ (N : Node d L) (m n v R : ℕ) (b s : Torus d L),
    oriented N m n v R b s → ∀ (C : ℝ) (W : TayWords), 1 ≤ C → tayWordsOK C n m W →
    ∃ (E : Expansion d L) (P : Form d L),
      taylorOK (2*C) E N (b+b+s) m n R ∧ tayLocal (2*C) n m R P ∧
      (∀ σ y, P.value σ y = tayPoly W (y+b) s σ) ∧
      ∀ σ x, tayOutput E σ x =
        -(∑ y, matrix N.chain σ false x y * N.input.value σ y * P.value σ y)

def tayBad (B : Finset (Torus d L)) (N : Node d L) (F P : Form d L)
    (b s : Torus d L) : Field d L := fun σ x =>
  ∑ y, if y+b ∈ shiftPins x B ∨ y+b+s ∈ shiftPins x B then
    interaction N F.value x y σ * (1 + P.value σ y) -
      oneSwap b s y (interaction N F.value x y) σ else 0

def TayCorrectionStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), chainFacts d L → tayForms d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
    ∀ (C : ℝ) (P : Form d L), 1 ≤ C → tayLocal C n m R P →
    ∃ U : Form d L, U.Valid (n+4*m) (8*R+4*m+3) ∧ U.width ≤ v+4*m ∧
      U.mass ≤ B.card * wordCost (8*C) n m ∧
      ∀ σ x, |tayBad B N F P b s σ x - U.value σ x / d.val| ≤
        B.card * wordCost (8*C) n m * Real.sqrt (rho d L)

end Parisi
