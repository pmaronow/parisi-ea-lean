module
public import Parisi.ColumnSwap.Statements.Schur

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Filter

namespace ColumnSwap
variable {d : Dim} {L : Side}

structure Cut (d : Dim) (L : Side) where
  left : Chain d L
  mid : Form d L
  right : Chain d L

def Cut.push (f : Factor d L) (c : Cut d L) : Cut d L :=
  { c with left := f :: c.left }

def cuts : Chain d L → List (Cut d L)
  | [] => []
  | .conv a :: J => (cuts J).map (Cut.push (.conv a))
  | .mult C :: J => ⟨[], C, J⟩ :: (cuts J).map (Cut.push (.mult C))

def Cut.Good (c : Cut d L) (J : Chain d L) (r : Torus d L) (n R : ℕ) : Prop :=
  chainOK c.left r n R ∧ c.mid.Small n R ∧ IsEven r c.mid.value ∧
  chainOK c.right r n R ∧ 0 < len c.right ∧ len c.right ≤ len J ∧
  len c.left < len J ∧ chainWidth c.left + c.mid.width + chainWidth c.right ≤ chainWidth J ∧
  (starts J → 0 < len c.left ∧ starts c.left)

def shifted (Q : Chain d L) (b s : Torus d L) (σ : Config d L) (u : Bool) : Mat d L :=
  fun z y => matrix Q (turn b s y σ) u z y

def piece (b s : Torus d L) (σ : Config d L) (u : Bool) (c : Cut d L) : Mat d L :=
  mul (matrix c.left σ) (deltaMat c.mid.value b s σ (shifted c.right b s σ u))

def pieces (l : List (Cut d L)) (b s : Torus d L) (σ : Config d L) (u : Bool) : Mat d L :=
  (l.map (piece b s σ u)).sum

def scalesOK (d : Dim) : Prop :=
  0 ≤ 2 * eta d ∧ 2 * eta d ≤ 1 ∧ 1 ≤ Real.log d.val

def tailRate (d : Dim) (j : ℕ) : ℝ := (2:ℝ)^j / d.val

def dropRate (d : Dim) (L : Side) (j : ℕ) : ℝ := 2^j * Real.sqrt (rho d L)

def chainRow (d : Dim) (j : ℕ) : ℝ :=
  if j=0 then 1 else Real.sqrt (2/(d.val : ℝ)) * (2*eta d)^(j-1)

end ColumnSwap
open ColumnSwap

def csCutWidthsStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L),
    ((cuts J).map fun c => c.mid.width).sum = chainWidth J ∧
    ∀ c ∈ cuts J, J = c.left ++ (.mult c.mid :: c.right)

def csCutShapeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (r : Torus d L) (n R : ℕ) (c : Cut d L),
    J = c.left ++ (.mult c.mid :: c.right) → ends J → chainOK J r n R → c.Good J r n R

def csPushPiecesStatement : Prop :=
  ∀ {d : Dim} {L : Side} (f : Factor d L) (l : List (Cut d L)) (b s : Torus d L)
    (σ : Config d L),
    pieces (l.map (Cut.push f)) b s σ false =
      mul (factorValue false σ f) (pieces l b s σ false)

def csConsDiffStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (b s : Torus d L) (σ : Config d L)
    (f : Factor d L),
    matrix (f :: J) σ - column (f :: J) b s σ =
      (match f with
        | .conv _ => 0
        | .mult C => piece b s σ false ⟨[], C, J⟩) +
      mul (factorValue false σ f) (matrix J σ - column J b s σ)

def csTelescopeStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (b s : Torus d L) (σ : Config d L),
    matrix J σ - column J b s σ = pieces (cuts J) b s σ false

def csScalesStatement : Prop :=
  ∀ᶠ d : Dim in atTop, ∀ L : Side, SpectrumFacts d L → scalesOK d

def csContractStatement : Prop :=
  ∀ {d : Dim} {L : Side}, scalesOK d → chainFacts d L →
    ∀ (J : Chain d L) (r : Torus d L) (n R : ℕ), chainOK J r n R →
    ∀ σ, OpBound (matrix J σ) 1

def csSuffixStatement : Prop :=
  ∀ {d : Dim} {L : Side}, chainFacts d L →
    ∀ (Q : Chain d L) (r : Torus d L) (n R j : ℕ), chainOK Q r n R →
    0 < len Q → len Q ≤ j → ∀ (b s : Torus d L) (σ : Config d L) (z y : Torus d L),
      |shifted Q b s σ false z y| ≤ tailRate d j ∧
      |shifted Q b s σ false z y - shifted Q b s σ true z y| ≤ dropRate d L j

def csPieceDiffStatement : Prop :=
  ∀ {d : Dim} {L : Side} (b s : Torus d L) (σ : Config d L) (c : Cut d L),
    piece b s σ false c - piece b s σ true c =
    mul (matrix c.left σ) (deltaMat c.mid.value b s σ
      (shifted c.right b s σ false - shifted c.right b s σ true))

def csPieceBoundsStatement : Prop :=
  ∀ {d : Dim} {L : Side}, scalesOK d → chainFacts d L →
    ∀ (J : Chain d L) (b s : Torus d L) (n R j : ℕ), ends J → chainOK J (b+b+s) n R →
    len J ≤ j → ∀ σ c, c ∈ cuts J →
      OpBound (piece b s σ false c) (4 * c.mid.width * tailRate d j) ∧
      OpBound (piece b s σ false c - piece b s σ true c) (4 * c.mid.width * dropRate d L j)

def csTriangleStatement : Prop :=
  ∀ {d : Dim} {L : Side} (u v : Vec d L) (a b t : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ t → sizeSq u ≤ a^2 * t → sizeSq v ≤ b^2 * t →
    sizeSq (u + v) ≤ (a+b)^2 * t ∧ sizeSq (u - v) ≤ (a+b)^2 * t

def csOpSumStatement : Prop :=
  csTriangleStatement →
  ∀ {d : Dim} {L : Side} (l : List (Cut d L)) (f : Cut d L → Mat d L) (a : ℝ),
    0 ≤ a → (∀ c ∈ l, OpBound (f c) (4 * c.mid.width * a)) →
    OpBound (l.map f).sum (4 * ((l.map fun c => c.mid.width).sum : ℕ) * a)

def csSumDiffStatement : Prop :=
  ∀ {d : Dim} {L : Side} (l : List (Cut d L)) (b s : Torus d L) (σ : Config d L),
    pieces l b s σ false - pieces l b s σ true =
    (l.map fun c => piece b s σ false c - piece b s σ true c).sum

def csTotalsStatement : Prop :=
  ∀ {d : Dim} {L : Side}, scalesOK d → chainFacts d L →
    ∀ (J : Chain d L) (b s : Torus d L) (n R j : ℕ), ends J → chainOK J (b+b+s) n R →
    len J ≤ j → ∀ σ,
    OpBound (matrix J σ - column J b s σ) (4 * chainWidth J * tailRate d j) ∧
    OpBound (matrix J σ - column J b s σ - pieces (cuts J) b s σ true)
      (4 * chainWidth J * dropRate d L j)

def csOpRowStatement : Prop :=
  ∀ {d : Dim} {L : Side} (M : Mat d L) (a : ℝ), OpBound M a → RowBound M a

def csPerturbStatement : Prop :=
  csTriangleStatement → csOpRowStatement →
  ∀ {d : Dim} {L : Side} (M H : Mat d L) (a b t u v : ℝ),
    OpBound M a → RowBound M b → OpBound (M-H) t → a+t ≤ u → b+t ≤ v →
    OpBound H u ∧ RowBound H v

def csSmallPowerStatement : Prop :=
  ∀ (d : Dim) (k v j : ℕ), scalesOK d → k ≤ v → smallSite d v j → 0 < j →
    4 * k * tailRate d j ≤ wRow d j ∧ wRow d j ≤ eta d

def csColumnRatesStatement : Prop :=
  ∀ (d : Dim) (k j : ℕ), scalesOK d → 0 < j →
    4 * k * tailRate d j ≤ wRow d j → wRow d j ≤ eta d →
    (2*eta d)^j + 4 * k * tailRate d j ≤ 3 * w d j ∧
    chainRow d j + 4 * k * tailRate d j ≤ 3 * wRow d j

def csEmptyStatement : Prop :=
  ∀ {d : Dim} {L : Side} (J : Chain d L) (b s : Torus d L),
    ends J → len J = 0 → ∀ σ,
      OpBound (column J b s σ) (3 * w d (len J)) ∧
      RowBound (column J b s σ) (3 * wRow d (len J))

def csColumnsStatement : Prop :=
  ∀ {d : Dim} {L : Side}, scalesOK d → chainFacts d L → columnFacts d L

end Parisi
