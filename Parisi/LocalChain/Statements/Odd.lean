module

public import Parisi.Core.Interface
public import Parisi.Spatial.Iteration

@[expose] public section
noncomputable section

namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def LCOddD (r z : Torus d L) := r - z

def LCOddB (r b z : Torus d L) := Equiv.swap b (LCOddD r b) z

def LCOddS (r b : Torus d L) := LCOddD r b - b

def LCOddP (r : Torus d L) (U : Finset (Torus d L)) (z : Torus d L) :=
  if z ∈ U ∨ LCOddD r z ∈ U then LCOddD r z else z

def LCOddWithin (r : Torus d L) (P : Torus d L → Torus d L) : Prop :=
  ∀ z, P z = z ∨ P z = LCOddD r z

def LCOddPull (P : Torus d L → Torus d L) (σ : Config d L) : Config d L :=
  fun i z => σ i (P z)

def LCOddBound (n R w : ℕ) (a : Atom d L) : Prop :=
  UnitTest a.test ∧ AtSites n a.offsets a.test ∧
    a.offsets.card ≤ w ∧ ∀ z ∈ a.offsets, radius z ≤ R

def LCOddTermAt (a : Atom d L) (c : ℝ) (P : Torus d L → Torus d L) : Atom d L :=
  ⟨c, a.offsets.image P, fun σ => a.test (LCOddPull P σ)⟩

def LCOddQuartet (a : Atom d L) (r : Torus d L) (P Q : Torus d L → Torus d L) :
    Form d L :=
  ⟨a.offsets.card, [LCOddTermAt a (1/4) P, LCOddTermAt a (-1/4) Q,
    LCOddTermAt a (-1/4) (LCOddD r ∘ P), LCOddTermAt a (1/4) (LCOddD r ∘ Q)]⟩

def LCOddValue (a : Atom d L) (r : Torus d L) (P Q : Torus d L → Torus d L)
    (τ : Config d L) : ℝ :=
  (a.test (LCOddPull P τ) - a.test (LCOddPull Q τ) -
    a.test (LCOddPull (LCOddD r ∘ P) τ) + a.test (LCOddPull (LCOddD r ∘ Q) τ)) / 4

def LCOddUnit (a : Atom d L) (r b : Torus d L) (P : Torus d L → Torus d L) :
    Component d L :=
  ⟨LCOddQuartet a r P (LCOddB r b ∘ P), b, LCOddS r b⟩

def LCOddGood (n R w : ℕ) (r : Torus d L) (u : Component d L) : Prop :=
  u.s ≠ 0 ∧ u.b + u.b + u.s = r ∧ radius u.b ≤ R ∧ radius u.s ≤ 3*R ∧
    u.form.Small n (2*R) ∧ u.form.width ≤ w ∧
    IsOdd r u.form.value ∧ antisymmetric u.form u.b u.s

def LCOddRep (n R w : ℕ) (r : Torus d L) (M : ℝ) (F : Field d L) : Prop :=
  ∃ l : List (ℝ × Component d L), mass l ≤ M ∧
    (∀ σ y, F σ y = evalList l (fun u => u.form.value σ y)) ∧
    ∀ t ∈ l, LCOddGood n R w r t.2

def LCOddPart (a : Atom d L) (r : Torus d L) (U : Finset (Torus d L)) : Field d L :=
  fun σ y => a.scalar * LCOddValue a r id (LCOddP r U) (move σ y)

def LCOddHalf (a : Atom d L) (r : Torus d L) : Field d L :=
  fun σ y => a.scalar *
    ((a.test (move σ y) - a.test (move (flipped σ (y+y+r)) y)) / 2)

def LCOddProjection (ψ : Form d L) (r : Torus d L) : Field d L :=
  fun σ y => (ψ.value σ y - ψ.value (flipped σ (y+y+r)) y) / 2

def LCOddCostOf (ψ : Form d L) : ℝ :=
  (ψ.atoms.map (fun a => |a.scalar| * (a.offsets.card : ℝ))).sum

def LCOddDistanceStatement : Prop :=
  Contracts.GeometryStatement → ∀ {d : Dim} {L : Side} (x y : Torus d L),
    radius (x - y) ≤ radius x + radius y

def LCOddSkipStatement : Prop :=
  ∀ {d : Dim} {L : Side} (r b : Torus d L) (U : Finset (Torus d L)),
    LCOddD r b = b ∨ LCOddD r b ∈ U → LCOddP r (insert b U) = LCOddP r U

def LCOddNextStatement : Prop :=
  ∀ {d : Dim} {L : Side} (r b : Torus d L) (U : Finset (Torus d L)),
    b ∉ U → LCOddD r b ∉ U → LCOddP r (insert b U) = LCOddB r b ∘ LCOddP r U

def LCOddOrbitStatement : Prop :=
  ∀ {d : Dim} {L : Side} (r b : Torus d L) (P : Torus d L → Torus d L),
    LCOddWithin r P → LCOddWithin r (LCOddD r ∘ P) ∧ LCOddWithin r (LCOddB r b ∘ P)

def LCOddTermStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R w : ℕ) (a : Atom d L) (r : Torus d L)
    (P : Torus d L → Torus d L) (c : ℝ), LCOddBound n R w a →
    (∀ z ∈ a.offsets, radius (LCOddD r z) ≤ 2*R) → LCOddWithin r P →
    LCOddBound n (2*R) a.offsets.card (LCOddTermAt a c P)

def LCOddEvalStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : Atom d L) (r : Torus d L)
    (P Q : Torus d L → Torus d L), (LCOddQuartet a r P Q).mass = 1 ∧
    ∀ σ y, (LCOddQuartet a r P Q).value σ y = LCOddValue a r P Q (move σ y)

def LCOddMoveStatement : Prop :=
  ∀ {d : Dim} {L : Side} (r b y : Torus d L) (σ : Config d L),
    move (flipped σ (y+y+r)) y = LCOddPull (LCOddD r) (move σ y) ∧
    move (fun i => σ i ∘ Equiv.swap (y+b) (y+b+LCOddS r b)) y =
      LCOddPull (LCOddB r b) (move σ y)

def LCOddFlipStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : Atom d L) (r : Torus d L)
    (P Q : Torus d L → Torus d L) (τ : Config d L),
    LCOddValue a r P Q (LCOddPull (LCOddD r) τ) = -LCOddValue a r P Q τ

def LCOddSwapStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : Atom d L) (r b : Torus d L)
    (P : Torus d L → Torus d L) (τ : Config d L),
    LCOddValue a r P (LCOddB r b ∘ P) (LCOddPull (LCOddB r b) τ) =
      -LCOddValue a r P (LCOddB r b ∘ P) τ

def LCOddDeltaStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : Atom d L) (r b : Torus d L) (U : Finset (Torus d L)),
    LCOddP r (insert b U) = LCOddB r b ∘ LCOddP r U →
    ∀ σ y, LCOddPart a r (insert b U) σ y =
      a.scalar * LCOddValue a r (LCOddP r U) (LCOddB r b ∘ LCOddP r U) (move σ y) +
        LCOddPart a r U σ y

def LCOddGrowStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R w : ℕ) (a : Atom d L) (r b : Torus d L)
    (U : Finset (Torus d L)), b ∉ U →
    LCOddRep n R w r (|a.scalar| * U.card) (LCOddPart a r U) →
    (LCOddPart a r (insert b U) = LCOddPart a r U ∨
      ∃ u : Component d L, LCOddGood n R w r u ∧
        ∀ σ y, LCOddPart a r (insert b U) σ y =
          a.scalar * u.form.value σ y + LCOddPart a r U σ y) →
    LCOddRep n R w r (|a.scalar| * (insert b U : Finset _).card) (LCOddPart a r (insert b U))

def LCOddFullStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n : ℕ) (a : Atom d L) (r : Torus d L),
    AtSites n a.offsets a.test →
    (∀ σ y, move (flipped σ (y+y+r)) y = LCOddPull (LCOddD r) (move σ y)) →
    LCOddPart a r a.offsets = LCOddHalf a r

def LCOddCostStatement : Prop :=
  ∀ {d : Dim} {L : Side} (ψ : Form d L),
    (∀ a ∈ ψ.atoms, a.offsets.card ≤ ψ.width) →
    LCOddCostOf ψ ≤ ψ.mass * (ψ.width : ℝ)

def LCOddCollectStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (ψ : Form d L) (r : Torus d L),
    (∀ a ∈ ψ.atoms, LCOddRep n R ψ.width r (|a.scalar| * a.offsets.card) (LCOddHalf a r)) →
    LCOddRep n R ψ.width r (LCOddCostOf ψ) (LCOddProjection ψ r)

def LCOddFinishStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (ψ : Form d L) (r : Torus d L),
    ψ.mass ≤ 1 → IsOdd r ψ.value → LCOddCostOf ψ ≤ ψ.mass * (ψ.width : ℝ) →
    LCOddRep n R ψ.width r (LCOddCostOf ψ) (LCOddProjection ψ r) →
    LCOddRep n R ψ.width r ψ.width ψ.value

def LCOddSmallStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R w : ℕ) (a : Atom d L) (r b : Torus d L)
    (P : Torus d L → Torus d L), LCOddBound n R w a →
    (∀ z ∈ a.offsets, radius (LCOddD r z) ≤ 2*R) → LCOddWithin r P →
    (LCOddUnit a r b P).form.Small n (2*R)

def LCOddParityStatement : Prop :=
  ∀ {d : Dim} {L : Side} (a : Atom d L) (r b : Torus d L)
    (P : Torus d L → Torus d L), IsOdd r (LCOddUnit a r b P).form.value ∧
      antisymmetric (LCOddUnit a r b P).form b (LCOddS r b)

def LCOddPieceStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R w : ℕ) (a : Atom d L) (r b : Torus d L)
    (P : Torus d L → Torus d L), LCOddBound n R w a → radius r ≤ R →
    b ∈ a.offsets → LCOddD r b ≠ b → LCOddWithin r P →
    LCOddGood n R w r (LCOddUnit a r b P)

def LCOddStageStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R w : ℕ) (a : Atom d L) (r b : Torus d L)
    (U : Finset (Torus d L)), LCOddBound n R w a → radius r ≤ R →
    b ∈ a.offsets → b ∉ U →
    LCOddRep n R w r (|a.scalar| * U.card) (LCOddPart a r U) →
    LCOddRep n R w r (|a.scalar| * (insert b U : Finset _).card) (LCOddPart a r (insert b U))

def LCOddAtomStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R w : ℕ) (a : Atom d L) (r : Torus d L),
    LCOddBound n R w a → radius r ≤ R →
    LCOddRep n R w r (|a.scalar| * a.offsets.card) (LCOddHalf a r)

def LCOddFormStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (ψ : Form d L) (r : Torus d L),
    ψ.Valid n R → radius r ≤ R →
    LCOddRep n R ψ.width r (LCOddCostOf ψ) (LCOddProjection ψ r)

def LCOddStatement : Prop := ∀ (d : Dim) (L : Side), decomposeOdd d L

def LCOddLeavesStatement : Prop :=
  LCOddDistanceStatement ∧ LCOddSkipStatement ∧ LCOddNextStatement ∧
  LCOddOrbitStatement ∧ LCOddTermStatement ∧ LCOddEvalStatement ∧
  LCOddMoveStatement ∧ LCOddFlipStatement ∧ LCOddSwapStatement ∧
  LCOddDeltaStatement ∧ LCOddGrowStatement ∧ LCOddFullStatement ∧
  LCOddCostStatement ∧ LCOddCollectStatement ∧ LCOddFinishStatement

end Parisi
