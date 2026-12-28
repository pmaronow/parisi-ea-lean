module
public import Parisi.PinLikelihood.Statements.Scalar
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace Parisi
open Local Spatial

variable {d : Dim} {L : Side}

def plV (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L) : ℝ :=
  if y ∈ B then 0 else tiltVar p B y

def plRow (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L) :
    Noise (Torus d L) :=
  Sum.elim (fun _ => 0) fun e =>
    if y ∉ B ∧ Sum.inr e ∈ incident B ∧ y ∈ e.val then
      amplitudes p (torusK d L) (.inr e) else 0

def plShift (p : Parameters) (B : Finset (Torus d L)) (y : Torus d L)
    (z : Noise (Torus d L)) : ℝ := lin (plRow p B y) z

def plProfileStatement : Prop :=
  ∀ (d : Dim) (L : Side), ValidProfile (torusK d L) ∧ ∀ x, (∑ y, torusK d L x y) = 1

def plEnumerateStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (B : Finset V) (y : V), y ∉ B →
    ∀ f : Sym2 V → ℝ,
      (∑ e : Edge V, if y ∈ e.val ∧ ∃ x ∈ B, x ∈ e.val then f e.val else 0) =
        ∑ x ∈ B, f (Sym2.mk x y)

def plEdgeSquareStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), ValidProfile (torusK d L) →
    ∀ (B : Finset (Torus d L)) (y : Torus d L), y ∉ B → ∀ e : Edge (Torus d L),
      plRow p B y (.inr e) ^ 2 =
        if y ∈ e.val ∧ ∃ x ∈ B, x ∈ e.val then p.t * edgeEntry (torusK d L) e else 0

def plDiagonalRowStatement : Prop :=
  plEnumerateStatement → plEdgeSquareStatement → plProfileStatement →
    ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y : Torus d L),
      lin (plRow p B y) (plRow p B y) = plV p B y

def plOffDiagonalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y w : Torus d L),
    y ≠ w → lin (plRow p B y) (plRow p B w) = 0

def plRowSupportStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y : Torus d L)
    (c : Features (Torus d L)), c ∉ incident B → plRow p B y c = 0

def plShiftEvalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y : Torus d L)
    (z : Noise (Torus d L)),
    plShift p B y z = if y ∈ B then 0 else tiltField p B y z

def plRowGramStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y w : Torus d L),
    lin (plRow p B y) (plRow p B w) = if y = w then plV p B y else 0

def plVarianceNonnegStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y : Torus d L),
    0 ≤ plV p B y

def plPointVarianceStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (y : Torus d L),
    plV p B y ≤ p.t * B.card / (2 * d.val : ℝ)

def plSumVarianceStatement : Prop :=
  plProfileStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)),
    (∑ y, plV p B y) ≤ p.t * B.card

end Parisi
