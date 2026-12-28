module
public import Parisi.OddExpansion.Statements.Finite
public import Parisi.OddExpansion.Statements.Errors

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

def oeDot {d : Dim} {L : Side} {n : ℕ} (q : OETuple d L n → ℝ)
    (F Y : Field d L) : ℝ :=
  mean (fun x => ∑ u, q u * (F (oeExtend u) x * Y (oeExtend u) x))

def oeCSStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (q : OETuple d L n → ℝ), (∀ u, 0 ≤ q u) →
    ∀ F Y : Field d L,
      |oeDot q F Y| ≤ Real.sqrt (oeDot q F F) * Real.sqrt (oeDot q Y Y)

def oeOpMeanStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (q : OETuple d L n → ℝ), (∀ u, 0 ≤ q u) →
    ∀ (J : Chain d L) (Z : Field d L) (a : ℝ), 0 ≤ a →
      (∀ σ, OpBound (matrix J σ false) a) →
      Real.sqrt (oeDot q (applyChain J Z) (applyChain J Z)) ≤
        a * Real.sqrt (oeDot q Z Z)

def oeSampleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (p : Parameters) (i : System)
    (q : OETuple d L n → ℝ),
    (∀ f : Test d L, First n f → expect p i ∅ f = ∑ u, q u * f (oeExtend u)) →
    ∀ (F Y : Field d L), FieldFirst n F → FieldFirst n Y →
      mean (fun x => expect p i ∅ (fun σ => F σ x * Y σ x)) = oeDot q F Y ∧
        rms p i F = Real.sqrt (oeDot q F F)

def oeOperatorStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (i : System) (n R : ℕ) (r : Torus d L) (F Z : Field d L) (J : Chain d L) (a : ℝ),
      FieldFirst n F → FieldFirst n Z → chainOK J r n R → 0 ≤ a →
      (∀ σ, OpBound (matrix J σ false) a) →
      |pairing p i F J Z| ≤ rms p i F * (a * rms p i Z)

def oeLengthStatement : Prop :=
  ∀ (d : Dim) (L : Side) (s : Torus d L), Real.sqrt (lengthSq s) ≤ radius s

def oeHighSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (p : Parameters) (i : System) (F : Field d L)
    (j R : ℕ) (s : Torus d L) (Z : Field d L), oeEta d →
    Real.sqrt (lengthSq s) ≤ radius s → radius s ≤ 3*R →
    rms p i Z ≤ Real.sqrt (lengthSq s) * Real.sqrt (g p d L i) →
    rms p i F * ((2 * eta d)^j * rms p i Z) ≤
      6 * R * w d j * Real.sqrt (g p d L i) * rms p i F

def oeHighStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L → oeEta d → chainFacts d L →
    ∀ (i : System), highFacts p i d L →
    ∀ (e : Emission d L) (r : Torus d L) (m n v R : ℕ) (F : Field d L),
      e.OK r m (n+4*m) v (8*R+4*m+3) → radius e.shift.s ≤ 3*R → FieldFirst n F →
      |pairing p i F e.chain e.shift.field| ≤
        6 * R * w d (len e.chain) * Real.sqrt (g p d L i) * rms p i F

def oeListBoundStatement : Prop :=
  ∀ (X : Type) (l : List (ℝ × X)) (f : X → ℝ) (b a : ℝ), 0 ≤ b → mass l ≤ a →
    (∀ u ∈ l, |f u.2| ≤ b) → |evalList l f| ≤ a * b

def oeSignalsStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L → oeEta d → chainFacts d L →
    ∀ (i : System), highFacts p i d L →
    ∀ (c : ℝ) (E : Expansion d L) (N : Node d L) (r : Torus d L)
      (m n R : ℕ) (F : Field d L), taylorOK c E N r m n R → FieldFirst n F →
      |E.signalsAt p i F| ≤
        wordCost c n m * (6 * R * w d (len N.chain) * Real.sqrt (g p d L i) * rms p i F)

def oeOscStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), oeLaw p d L →
    ∀ (i : System) (n : ℕ) (F : Field d L), FieldFirst n F → 0 ≤ osc p i F

end Parisi
