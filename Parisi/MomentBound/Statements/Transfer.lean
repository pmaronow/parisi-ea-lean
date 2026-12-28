module
public import Parisi.MomentBound.Statements.Scalar
public import Parisi.Spatial.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts Filter

def mbB (d : Dim) (L : Side) : Finset (Torus d L) := {0, unit d L}

def mbU (d : Dim) (L : Side) (m : ℕ) : Test d L :=
  fun σ => |mbX d L σ 0|^(2*m)

def mbRawMoment (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ) : ℝ :=
  expect p i (mbB d L) (fun σ => (grad d L σ 0)^(2*m))

def mbP (C : ℝ) : ℝ := Real.exp (18*C)

def mbPinCompare (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) (m : ℕ) : Prop :=
  mbM p d L i m ≤ mbP C * expect p i (mbB d L) (mbU d L m) ∧
  expect p i (mbB d L) (mbU d L m) ≤ mbP C * mbM p d L i m

def MbEligibleStatement : Prop :=
  ∀ d L m, mbRep d L → FieldFirst 2 (mbX d L) → eligible 2 (mbU d L m) (mbB d L)

def MbRawMomentStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (m : ℕ),
    mbLaw p i (mbB d L) → eligible 2 (mbU d L m) (mbB d L) →
    expect p i (mbB d L) (mbU d L m) = mbRawMoment p d L i m

def MbAlongStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (U : Test d L) (x s : Torus d L), First 2 U →
    along p i B x s U 0 = expect p i B U

def MbPinCompareStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (i : System) (m : ℕ),
    mbUnit d L → pinLaw p C i (mbB d L) → eligible 2 (mbU d L m) (mbB d L) →
    mbPinCompare p C d L i m

def MbEvenStatement : Prop :=
  StarGeometryStatement → ∀ p : Parameters, ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (m : ℕ), mbUnit d L → 4 ≤ m → mbPinRange d m →
      evenDiff p (mbB d L) m ≤ mbFloor d m

def MbTransferStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (C : ℝ) (d : Dim) (L : Side) (m : ℕ),
    auxFacts p d L → (∀ i, pinLaw p C i (mbB d L)) →
    evenDiff p (mbB d L) m ≤ mbFloor d m →
    mbM p d L .original m ≤ mbP C * (mbP C * mbM p d L .auxiliary m + mbFloor d m)

def MbCombineStatement : Prop :=
  ∀ (J C : ℝ) (d : Dim) (m : ℕ) (M : System → ℝ), 0 ≤ J → 0 < C → 4 ≤ m →
    M .auxiliary ≤ mbCost J m * mbFloor d m →
    M .original ≤ mbP C * (mbP C * M .auxiliary + mbFloor d m) →
    ∀ i, M i ≤ mbCost (J+36*C+1) m * mbFloor d m

def MbHSqStatement : Prop :=
  ∀ (p : Parameters) (I : ℝ) (d : Dim) (L : Side) (i : System) (m : ℕ),
    0 ≤ I → 4 ≤ m → mbM p d L i m ≤ mbCost I m * mbFloor d m →
    hMoment p d L i m ^ 2 ≤ 4 * mbCost I m * mbFloor d m

def MbHBoundStatement : Prop :=
  ∀ (I : ℝ) (d : Dim) (m : ℕ) (h : ℝ),
    0 ≤ I → 4 ≤ m → h^2 ≤ 4 * mbCost I m * mbFloor d m →
    h ≤ mbCost (I+4) m * Real.rpow d.val (-(m:ℝ)/2)

def MbPathStatement : Prop :=
  ∀ (I : ℝ) (d : Dim) (m r : ℕ) (h X : ℝ),
    4 ≤ m → h^2 ≤ 4 * mbCost I m * mbFloor d m →
    Real.sqrt X ≤ (2 * (1 + (r:ℝ)))^m * h →
    X ≤ mbCost (I+4) m * (1 + (r:ℝ))^(2*m) * mbFloor d m

def MbExtendStatement : Prop :=
  ∀ (p : Parameters) (I : ℝ) (d : Dim) (L : Side), 0 ≤ I →
    (∀ i, highFacts p i d L) →
    (∀ m, momentRange d m → ∀ i, mbM p d L i m ≤ mbCost I m * mbFloor d m) →
    moments p (I+4) d L

def MbFourStatement : Prop :=
  MomentBoundStatement → ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ d : Dim in atTop, ∀ (L : Side) (i : System) (s : Torus d L), radius s = 1 →
      rowMoment p i 4 s ≤ C * Real.rpow d.val (-4:ℝ)

end Parisi
