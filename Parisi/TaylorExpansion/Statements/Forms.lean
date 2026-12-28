module
public import Parisi.TaylorExpansion.Statements.Base

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

def TayFormWeakenStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R n' v' R' : ℕ) (c c' : ℝ) (f : Field d L),
    tayRep n v R c f → n ≤ n' → v ≤ v' → R ≤ R' → c ≤ c' → tayRep n' v' R' c' f

def TayFormAddStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (c e : ℝ) (f g : Field d L),
    tayRep n v R c f → tayRep n v R e g →
    tayRep n v R (c+e) (fun σ x => f σ x + g σ x)

def TayFormMulStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v w R : ℕ) (c e : ℝ) (f g : Field d L),
    tayRep n v R c f → tayRep n w R e g →
    tayRep n (v+w) R (c*e) (fun σ x => f σ x * g σ x)

def TayFormScaleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (c a : ℝ) (f : Field d L), tayRep n v R c f →
    tayRep n v R (|a| * c) (fun σ x => a * f σ x)

def TayFormMoveStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (n v R : ℕ) (c : ℝ) (f : Field d L)
    (h : Torus d L), tayRep n v R c f →
    tayRep n v (R + radius h) c (fun σ x => f σ (x+h))

def TayFormSwapStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (c : ℝ) (f : Field d L) (h k : Torus d L),
    tayRep n v R c f → radius h ≤ R → radius k ≤ R →
    tayRep n v R c (fun σ x => swapTest (x+h) (x+k) (fun τ => f τ x) σ)

def TayFormBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n v R : ℕ) (c : ℝ) (f : Field d L), tayRep n v R c f →
    ∀ σ x, |f σ x| ≤ c

def TayFormsStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), tayForms d L

end Parisi
