module
public import Parisi.Spatial.Series

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi.Spatial

variable {d : Dim} {L : Side}

structure Atom (d : Dim) (L : Side) where
  scalar : ℝ
  offsets : Finset (Torus d L)
  test : Test d L

structure Form (d : Dim) (L : Side) where
  width : ℕ
  atoms : List (Atom d L)

def Form.value (F : Form d L) : Field d L := fun σ x =>
  (F.atoms.map (fun a => a.scalar * a.test (move σ x))).sum

def Form.mass (F : Form d L) : ℝ := (F.atoms.map (fun a => |a.scalar|)).sum

def Form.Valid (F : Form d L) (n R : ℕ) : Prop :=
  ∀ a ∈ F.atoms, UnitTest a.test ∧ AtSites n a.offsets a.test ∧
    a.offsets.card ≤ F.width ∧ ∀ x ∈ a.offsets, radius x ≤ R

def Form.Small (F : Form d L) (n R : ℕ) : Prop := F.Valid n R ∧ F.mass ≤ 1

def IsOdd (r : Torus d L) (F : Field d L) : Prop :=
  ∀ σ x, F (flipped σ (x + x + r)) x = - F σ x

def IsEven (r : Torus d L) (F : Field d L) : Prop :=
  ∀ σ x, F (flipped σ (x + x + r)) x = F σ x

def convolve (s : Torus d L) (unfiltered : Bool := false) : Mat d L :=
  let K := torusK d L
  let A := if unfiltered then K else mul K (low d L)
  fun x y => A x y + K 0 s * identity d L x y

inductive Factor (d : Dim) (L : Side)
  | conv (s : Torus d L)
  | mult (C : Form d L)

abbrev Chain (d : Dim) (L : Side) := List (Factor d L)

def factorWidth : Factor d L → ℕ
  | .conv _ => 0
  | .mult C => C.width

def chainWidth (J : Chain d L) : ℕ := (J.map factorWidth).sum

def len (J : Chain d L) : ℕ :=
  (J.map (fun f => match f with | .conv _ => 1 | .mult _ => 0)).sum

def starts : Chain d L → Prop
  | [] => True
  | .conv _ :: _ => True
  | .mult _ :: _ => False

def ends (J : Chain d L) : Prop := starts J.reverse

def chainOK (J : Chain d L) (r : Torus d L) (n R : ℕ) : Prop :=
  ∀ C, Factor.mult C ∈ J → C.Small n R ∧ IsEven r C.value

def factorValue (unfiltered : Bool) (σ : Config d L) : Factor d L → Mat d L
  | .conv s => convolve s unfiltered
  | .mult C => diag (C.value σ)

def matrix (J : Chain d L) (σ : Config d L) (unfiltered : Bool := false) : Mat d L :=
  J.foldr (fun f M => mul (factorValue unfiltered σ f) M) (identity d L)

def applyChain (J : Chain d L) (ψ : Field d L) : Field d L :=
  fun σ => act (matrix J σ) (ψ σ)

def w (d : Dim) (j : ℕ) : ℝ := if j = 0 then 1 else eta d

def wRow (d : Dim) (j : ℕ) : ℝ :=
  if j = 0 then 1 else Real.rpow d.val ((-1:ℝ)/2)

def osc (p : Parameters) (i : System) (F : Field d L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun s : Torus d L =>
    mean (fun x => expect p i ∅ fun σ =>
      Real.sqrt (∑ y, (F σ x - swapTest y (y+s) (fun τ => F τ x) σ)^2))

def pairing (p : Parameters) (i : System) (F : Field d L) (J : Chain d L)
    (ψ : Field d L) : ℝ :=
  mean fun x => expect p i ∅ (fun σ => F σ x * applyChain J ψ σ x)

def pinnedPair (p : Parameters) (i : System) (B : Finset (Torus d L))
    (F : Form d L) (J : Chain d L) (ψ : Field d L) : ℝ :=
  expect p i B (fun σ => F.value σ 0 * applyChain J ψ σ 0)

structure Node (d : Dim) (L : Side) where
  chain : Chain d L
  input : Form d L

def Node.width (N : Node d L) : ℕ := chainWidth N.chain + N.input.width

def Node.OK (N : Node d L) (r : Torus d L) (n v R : ℕ) : Prop :=
  chainOK N.chain r n R ∧ N.input.Small n R ∧ IsOdd r N.input.value ∧ N.width ≤ v

def Node.eval (N : Node d L) (p : Parameters) (i : System) (F : Field d L) : ℝ :=
  pairing p i F N.chain N.input.value

def Node.pin (N : Node d L) (p : Parameters) (i : System)
    (B : Finset (Torus d L)) (F : Form d L) : ℝ :=
  pinnedPair p i B F N.chain N.input.value

structure Shift (d : Dim) (L : Side) where
  b : Torus d L
  s : Torus d L
  a : ℕ
  a' : ℕ

def Shift.OK (S : Shift d L) (r : Torus d L) (n R : ℕ) : Prop :=
  S.s ≠ 0 ∧ S.b + S.b + S.s = r ∧ radius S.b ≤ R ∧ radius S.s ≤ R ∧
    S.a < n ∧ S.a' < n ∧ S.a ≠ S.a'

def Shift.field (S : Shift d L) : Field d L :=
  fun σ x => highField S.s S.a S.a' σ (x + S.b)

def chainFacts (d : Dim) (L : Side) : Prop :=
  (∀ (s : Torus d L) (a b : ℕ) (σ : Config d L),
    row s a b σ = highField s a b σ + act (convolve s) (phiDiff s a b σ)) ∧
  ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
    let j := len J
    (∀ σ x y a, matrix J (flipped σ a) false x y = matrix J σ false (a-r-x) (a-r-y)) ∧
    (∀ σ, OpBound (matrix J σ) ((2 * eta d)^j) ∧
       RowBound (matrix J σ) (if j=0 then 1 else Real.sqrt (2/(d.val : ℝ)) * (2*eta d)^(j-1))) ∧
    (0 < j →
      (∀ σ x y, |matrix J σ false x y - matrix J σ true x y| ≤ 2^j * Real.sqrt (rho d L) ∧
        |matrix J σ false x y| ≤ (2:ℝ)^j / d.val) ∧
      ∀ b : Torus d L, ∃ U : Form d L, U.Valid n (j+R) ∧
        U.mass ≤ (2:ℝ)^j / d.val ∧ U.width ≤ chainWidth J ∧
        ∀ σ x, U.value σ x = matrix J σ true x (x + b))

def highFacts (p : Parameters) (i : System) (d : Dim) (L : Side) : Prop :=
  (∀ (S : Shift d L) (r : Torus d L) (n R : ℕ), S.OK r n R →
    IsOdd r S.field ∧
    rms p i S.field ≤ Real.sqrt (lengthSq S.s) * Real.sqrt (g p d L i) ∧
    osc p i S.field ≤ 8 * Real.sqrt (rho d L)) ∧
  ∀ (s : Torus d L), s ≠ 0 → ∀ m : ℕ, 4 ≤ m →
    Real.sqrt (rowMoment p i m s) ≤
      (2 * (1 + (radius s : ℝ)))^m * hMoment p d L i m

def FieldFirst (n : ℕ) (F : Field d L) : Prop := ∀ x, First n (fun σ => F σ x)

def oneSwap (b s y : Torus d L) (F : Test d L) : Test d L :=
  swapTest (y+b) (y+b+s) F

def column (J : Chain d L) (b s : Torus d L) (σ : Config d L) : Mat d L :=
  fun x y => oneSwap b s y (fun τ => matrix J τ false x y) σ

def smallSite (d : Dim) (v j : ℕ) : Prop :=
  (v:ℝ) * 8^j ≤ Real.rpow d.val (1 / 4:ℝ)

def columnFacts (d : Dim) (L : Side) : Prop :=
  ∀ (J : Chain d L) (b s : Torus d L) (n v R : ℕ),
    s ≠ 0 → ends J → chainOK J (b+b+s) n R → chainWidth J ≤ v → smallSite d v (len J) →
    ∀ σ, OpBound (column J b s σ) (3 * w d (len J)) ∧
      RowBound (column J b s σ) (3 * wRow d (len J))

def antisymmetric (ψ : Form d L) (b s : Torus d L) : Prop :=
  ∀ y σ, oneSwap b s y (fun τ => ψ.value τ y) σ = -ψ.value σ y

def oriented (N : Node d L) (m n v R : ℕ) (b s : Torus d L) : Prop :=
  4 ≤ m ∧ 1 ≤ n ∧ 1 ≤ v ∧ s ≠ 0 ∧ radius b ≤ R ∧ radius s ≤ 3*R ∧
  N.OK (b+b+s) n v (2*R) ∧ ends N.chain ∧ len N.chain < 4*m ∧
  antisymmetric N.input b s ∧ smallSite d v (4*m)

end Parisi.Spatial
