module
public import Parisi.ColumnSwap.Statements.Columns
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

namespace ColumnSwap
variable {d : Dim} {L : Side}

def Rep (n R k : ℕ) (a : ℝ) (G : Field d L) : Prop :=
  ∃ U : Form d L, U.Valid n R ∧ U.width ≤ k ∧ U.mass ≤ a ∧ U.value = G

def action (C : Form d L) (Q : Chain d L) (ψ : Form d L) (b s : Torus d L) (u : Bool) :
    Field d L := fun σ =>
  act (deltaMat C.value b s σ (shifted Q b s σ u)) (ψ.value σ)

def atomDiff (b s h : Torus d L) (a : Atom d L) : Field d L := fun σ z =>
  a.scalar * (a.test (move σ z) - a.test (move (turn b s (z+h) σ) z))

def term (Q : Chain d L) (ψ : Form d L) (b s : Torus d L) (a : Atom d L)
    (h : Torus d L) : Field d L := fun σ z =>
  atomDiff b s h a σ z * shifted Q b s σ true z (z+h) * ψ.value σ (z+h)

def groupTerm (Q : Chain d L) (ψ : Form d L) (b s : Torus d L) (a : Atom d L) :
    Field d L := fun σ z => ∑ h ∈ offsets b s a.offsets, term Q ψ b s a h σ z

def localRad (m R : ℕ) := 8*R+4*m

def offsetOK (b s h : Torus d L) (R : ℕ) : Prop :=
  radius h ≤ 6*R ∧ radius (h+b) ≤ 5*R ∧ radius (h+b+s) ≤ 5*R

def distOK (d : Dim) (L : Side) : Prop :=
  GraphDistance (torusDist (d := d) (L := L)) ∧
    ∀ x y z : Torus d L, torusDist (x+z) (y+z) = torusDist x y

end ColumnSwap
open ColumnSwap

def csDistanceStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), distOK d L

def csFormBoundStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (U : Form d L), U.Valid n R →
    0 ≤ U.mass ∧ (∀ σ z, |U.value σ z| ≤ U.mass) ∧ FieldFirst n U.value

def csProductStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R k l : ℕ) (a b : ℝ) (G H : Field d L),
    Rep n R k a G → Rep n R l b H → Rep n R (k+l) (a*b) (fun σ z => G σ z * H σ z)

def csScaleFormStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R : ℕ) (U : Form d L) (c : ℝ), U.Valid n R →
    ∃ V : Form d L, V.Valid n R ∧ V.width = U.width ∧ V.mass = |c| * U.mass ∧
      ∀ σ x, V.value σ x = c * U.value σ x

def csOffsetRadiusStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L →
    ∀ (b s h : Torus d L) (R : ℕ), radius b ≤ R → radius s ≤ 3*R →
    (radius (h+b) ≤ 2*R ∨ radius (h+b+s) ≤ 2*R) → offsetOK b s h R

def csTurnMoveStatement : Prop :=
  ∀ {d : Dim} {L : Side} (b s h z : Torus d L) (σ : Config d L),
    move (turn b s (z+h) σ) z = turn b s h (move σ z)

def csAtomDiffStatement : Prop :=
  csTurnMoveStatement →
  ∀ {d : Dim} {L : Side} (b s h : Torus d L) (n R m k : ℕ) (a : Atom d L),
    offsetOK b s h R → UnitTest a.test → AtSites n a.offsets a.test →
    a.offsets.card ≤ k → (∀ z ∈ a.offsets, radius z ≤ 2*R) →
    Rep n (localRad m R) k (2 * |a.scalar|) (atomDiff b s h a)

def csSwappedFormStatement : Prop :=
  csTurnMoveStatement →
  ∀ {d : Dim} {L : Side} (b s h : Torus d L) (n R m k j : ℕ) (a : ℝ) (U : Form d L),
    offsetOK b s h R → j ≤ 4*m → U.Valid n (j+2*R) → U.width ≤ k → U.mass ≤ a →
    Rep n (localRad m R) k a (fun σ z => U.value (turn b s (z+h) σ) z)

def csTranslatedFormStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L →
    ∀ (h : Torus d L) (n R m : ℕ) (ψ : Form d L), radius h ≤ 6*R → ψ.Small n (2*R) →
    Rep n (localRad m R) ψ.width 1 (fun σ z => ψ.value σ (z+h))

def csTermStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → chainFacts d L →
    ∀ (C : Form d L) (Q : Chain d L) (ψ : Form d L) (b s : Torus d L) (n R m : ℕ),
      C.Small n (2*R) → chainOK Q (b+b+s) n (2*R) → 0 < len Q → len Q ≤ 4*m →
      ψ.Small n (2*R) → radius b ≤ R → radius s ≤ 3*R →
      ∀ a ∈ C.atoms, ∀ h ∈ offsets b s a.offsets,
        Rep n (localRad m R) (C.width + chainWidth Q + ψ.width)
          (2 * |a.scalar| * tailRate d (4*m) * 1) (term Q ψ b s a h)

def csOffsetSumStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R k : ℕ) (H : Finset (Torus d L)) (a : ℝ)
    (G : Torus d L → Field d L), (∀ h ∈ H, Rep n R k a (G h)) →
      Rep n R k (H.card * a) (fun σ z => ∑ h ∈ H, G h σ z)

def csAtomSumStatement : Prop :=
  ∀ {d : Dim} {L : Side} (n R k : ℕ) (C : Form d L) (b s : Torus d L)
    (t : ℝ) (G : Atom d L → Field d L), 0 ≤ t → C.mass ≤ 1 →
    (∀ a ∈ C.atoms, (offsets b s a.offsets).card ≤ 2*C.width) →
    (∀ a ∈ C.atoms, Rep n R k ((offsets b s a.offsets).card * (2 * |a.scalar| * t * 1)) (G a)) →
    Rep n R k (4 * C.width * t) (fun σ z => (C.atoms.map fun a => G a σ z).sum)

def csRegroupStatement : Prop :=
  csOffsetsStatement → csAtomChangeStatement →
  ∀ {d : Dim} {L : Side} (C : Form d L) (Q : Chain d L) (ψ : Form d L)
    (b s : Torus d L) (n R : ℕ), C.Valid n R →
    action C Q ψ b s true = fun σ z => (C.atoms.map fun a => groupTerm Q ψ b s a σ z).sum

def csLocalizeStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → chainFacts d L →
    ∀ (C : Form d L) (Q : Chain d L) (ψ : Form d L) (b s : Torus d L) (n R m : ℕ),
      C.Small n (2*R) → chainOK Q (b+b+s) n (2*R) → 0 < len Q → len Q ≤ 4*m →
      ψ.Small n (2*R) → radius b ≤ R → radius s ≤ 3*R →
      Rep n (localRad m R) (C.width + chainWidth Q + ψ.width)
        (4 * C.width * tailRate d (4*m)) (action C Q ψ b s true)

def csReflectFormStatement : Prop :=
  ∀ {d : Dim} {L : Side} (U : Form d L) (r : Torus d L),
    (IsOdd r U.value → ∀ σ a y, U.value (flipped σ a) y = - U.value σ (a-r-y)) ∧
    (IsEven r U.value → ∀ σ a y, U.value (flipped σ a) y = U.value σ (a-r-y))

def csReflectConvStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L → ∀ (s a x y : Torus d L),
    convolve s true (a-x) (a-y) = convolve s true x y

def csReflectChainStatement : Prop :=
  csReflectFormStatement → csReflectConvStatement →
  ∀ {d : Dim} {L : Side}, distOK d L →
    ∀ (Q : Chain d L) (r : Torus d L) (n R : ℕ), chainOK Q r n R → ∀ σ z y,
      matrix Q (flipped σ (z+z+r)) true z y = matrix Q σ true z (z+z-y)

def csConjugateStatement : Prop :=
  ∀ {d : Dim} {L : Side} (b s z y : Torus d L) (σ : Config d L),
    let a := z+z+(b+b+s)
    turn b s y (flipped σ a) = flipped (turn b s (z+z-y) σ) a

def csOddStatement : Prop :=
  ∀ {d : Dim} {L : Side}, distOK d L →
    ∀ (C : Form d L) (Q : Chain d L) (ψ : Form d L) (b s : Torus d L) (n R : ℕ),
    IsEven (b+b+s) C.value → chainOK Q (b+b+s) n R → IsOdd (b+b+s) ψ.value →
    IsOdd (b+b+s) (action C Q ψ b s true)

end Parisi
