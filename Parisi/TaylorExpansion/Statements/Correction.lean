module
public import Parisi.TaylorExpansion.Statements.Base

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def tayCOffsets (B : Finset (Torus d L)) (b s : Torus d L) : Finset (Torus d L) :=
  Finset.univ.filter fun h => h+b ∈ B ∨ h+b+s ∈ B

def tayCInteraction (N : Node d L) (F : Form d L) (h : Torus d L)
    (unfiltered : Bool) : Field d L := fun σ x =>
  F.value σ x * matrix N.chain σ unfiltered x (x+h) * N.input.value σ (x+h)

def tayCPart (P : Form d L) (b s h : Torus d L) (G : Field d L) : Field d L :=
  fun σ x => G σ x * (1 + P.value σ (x+h)) - oneSwap b s (x+h) (fun τ => G τ x) σ

def TayCReindexStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (N : Node d L) (F P : Form d L)
    (b s : Torus d L) (σ : Config d L) (x : Torus d L),
    tayBad B N F P b s σ x =
      ∑ h ∈ tayCOffsets B b s, tayCPart P b s h (tayCInteraction N F h false) σ x

def TayCCardStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (b s : Torus d L),
    (tayCOffsets B b s).card ≤ 2 * B.card

def TayCGeometryStatement : Prop :=
  GeometryStatement →
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (b s : Torus d L) (R : ℕ),
    nearPins B → radius b ≤ R → radius s ≤ 3*R →
    ∀ h ∈ tayCOffsets B b s, radius h ≤ 4*R+3 ∧
      radius (h+b) ≤ 8*R+3 ∧ radius (h+b+s) ≤ 8*R+3

def TayCInteractionRepStatement : Prop :=
  ∀ (d : Dim) (L : Side), chainFacts d L → tayForms d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
    ∀ h : Torus d L, radius h ≤ 4*R+3 →
      tayRep (n+4*m) v (8*R+4*m+3) ((2:ℝ)^(len N.chain) / d.val)
        (tayCInteraction N F h true)

def TayCInteractionErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side), chainFacts d L → tayForms d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
    ∀ h σ x, |tayCInteraction N F h false σ x - tayCInteraction N F h true σ x| ≤
      2^(len N.chain) * Real.sqrt (rho d L)

def TayCPartRepStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L →
    ∀ (m n v R : ℕ) (C : ℝ) (P : Form d L) (b s h : Torus d L),
      4 ≤ m → tayLocal C n m R P → radius h ≤ 4*R+3 →
      radius (h+b) ≤ 8*R+3 → radius (h+b+s) ≤ 8*R+3 →
    ∀ (c : ℝ) (G : Field d L), tayRep (n+4*m) v (8*R+4*m+3) c G →
      tayRep (n+4*m) (v+4*m) (8*R+4*m+3) (c * (2 + wordCost C n m))
        (tayCPart P b s h G)

def TayCPartErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L →
    ∀ (m n R : ℕ) (C : ℝ) (P : Form d L) (b s h : Torus d L),
      tayLocal C n m R P →
    ∀ (a e : ℝ) (G H : Field d L), (∀ σ x, |G σ x - H σ x| ≤ a * e) →
      ∀ σ x, |tayCPart P b s h G σ x - tayCPart P b s h H σ x| ≤
        a * (2 + wordCost C n m) * e

def TayCSumRepStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L →
    ∀ (n v R : ℕ) (a t : ℝ) (D : Finset (Torus d L)) (g : Torus d L → Field d L),
      (∀ h ∈ D, tayRep n v R (a / d.val * t) (g h)) →
      tayRep n v R (D.card * (a*t)) (fun σ x => d.val * ∑ h ∈ D, g h σ x)

def TayCSumErrorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (a e : ℝ) (D : Finset (Torus d L)) (f g : Torus d L → Field d L),
    (∀ h ∈ D, ∀ σ x, |f h σ x - g h σ x| ≤ a * e) →
    ∀ σ x, |(∑ h ∈ D, f h σ x) - d.val * (∑ h ∈ D, g h σ x) / d.val| ≤
      D.card * a * e

def TayCCostStatement : Prop :=
  ∀ (m n j k q : ℕ) (C : ℝ), 4 ≤ m → 1 ≤ n → j < 4*m → k ≤ 2*q → 1 ≤ C →
    (k:ℝ) * (2^j * (2 + wordCost C n m)) ≤ q * wordCost (8*C) n m

def TayCSingleStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), chainFacts d L → tayForms d L →
    ∀ (N : Node d L) (A m n v R : ℕ) (b s : Torus d L) (B : Finset (Torus d L))
      (F : Form d L), orientedPin N A m n v R b s B F →
    ∀ (C : ℝ) (P : Form d L), tayLocal C n m R P →
    ∀ h ∈ tayCOffsets B b s,
      tayRep (n+4*m) (v+4*m) (8*R+4*m+3)
        ((2:ℝ)^(len N.chain) / d.val * (2 + wordCost C n m))
        (tayCPart P b s h (tayCInteraction N F h true)) ∧
      ∀ σ x, |tayCPart P b s h (tayCInteraction N F h false) σ x -
          tayCPart P b s h (tayCInteraction N F h true) σ x| ≤
        2^(len N.chain) * (2 + wordCost C n m) * Real.sqrt (rho d L)

def TayCCollectStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayForms d L →
    ∀ (n v R : ℕ) (a t e q : ℝ) (D : Finset (Torus d L)) (f g : Torus d L → Field d L),
      0 ≤ e → D.card * (a*t) ≤ q →
      (∀ h ∈ D, tayRep n v R (a / d.val * t) (g h) ∧
        ∀ σ x, |f h σ x - g h σ x| ≤ a * t * e) →
    ∃ U : Form d L, U.Valid n R ∧ U.width ≤ v ∧ U.mass ≤ q ∧
      ∀ σ x, |(∑ h ∈ D, f h σ x) - U.value σ x / d.val| ≤ q * e

end Parisi
