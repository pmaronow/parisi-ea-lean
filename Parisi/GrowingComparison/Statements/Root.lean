module
public import Parisi.GrowingComparison.Statements.High
public import Parisi.Spatial.Iteration
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def gcAtom (t : ℝ) (z : Torus d L) : Atom d L :=
  ⟨t, {z}, fun σ => u σ 0 1 z⟩

def gcDiffForm (A B : Finset (Torus d L)) (t : ℝ) : Form d L :=
  ⟨1, A.toList.map (gcAtom t) ++ B.toList.map (gcAtom (-t))⟩

def gcLeft (d : Dim) (L : Side) : Form d L :=
  gcDiffForm (neighbors 0).val (neighbors (unit d L)).val (1 / (4 * d.val : ℝ))

def gcRight (d : Dim) (L : Side) : Form d L :=
  gcDiffForm {0} {unit d L} (1/2)

def gcNode (d : Dim) (L : Side) : Node d L :=
  ⟨[.conv 0], gcRight d L⟩

def gcJ (p : Parameters) (i : System) (B : Finset (Torus d L)) : ℝ :=
  expect p i B (fun σ => gradLo d L σ 0 * grad d L σ 0)

def gcDirection (d : Dim) (L : Side) : Prop :=
  radius (0 : Torus d L) = 0 ∧ radius (unit d L) = 1 ∧ unit d L ≠ 0

def gcDirectionStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), gcDirection d L

def gcFormSmallStatement : Prop :=
  ∀ (d : Dim) (L : Side) (A B : Finset (Torus d L)) (t : ℝ),
    (∀ z ∈ A, radius z ≤ 2) → (∀ z ∈ B, radius z ≤ 2) →
    ((A.card : ℝ) + B.card) * |t| ≤ 1 → (gcDiffForm A B t).Small 2 2

def gcFormValueStatement : Prop :=
  ∀ (d : Dim) (L : Side) (A B : Finset (Torus d L)) (t : ℝ) (σ : Config d L)
    (x : Torus d L), (gcDiffForm A B t).value σ x =
      t * ((∑ z ∈ A, u σ 0 1 (x+z)) - ∑ z ∈ B, u σ 0 1 (x+z))

def gcNeighborDataStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), gcDirection d L →
    let A := (neighbors (0 : Torus d L)).val
    let B := (neighbors (unit d L)).val
    (∀ z ∈ A, radius z ≤ 2) ∧ (∀ z ∈ B, radius z ≤ 2) ∧
    ((A.card : ℝ) + B.card) * |1 / (4 * d.val : ℝ)| ≤ 1

def gcNeighborActStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side) (σ : Config d L) (x z : Torus d L),
    act (torusK d L) (u σ 0 1) (x+z) =
      (2 * (d.val : ℝ))⁻¹ * ∑ y ∈ (neighbors z).val, u σ 0 1 (x+y)

def gcLeftStatement : Prop :=
  GeometryStatement → ∀ (d : Dim) (L : Side), gcDirection d L →
    (gcLeft d L).Small 2 2 ∧ ∀ σ x, 2 * (gcLeft d L).value σ x = grad d L σ x

def gcRightStatement : Prop :=
  ∀ (d : Dim) (L : Side), gcDirection d L →
    (gcRight d L).Small 2 2 ∧
    ∀ σ x, 2 * (gcRight d L).value σ x = phiDiff (unit d L) 0 1 σ x

def gcParityStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L),
    (∀ σ x, 2 * F.value σ x = phiDiff (unit d L) 0 1 σ x) →
    IsOdd (unit d L) F.value

def gcNodeInputStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)) (A m : ℕ),
    nearPins B → extended d A m B.card 2 2 2 → gcDirection d L →
    (gcLeft d L).Small 2 2 → (gcRight d L).Small 2 2 →
    IsOdd (unit d L) (gcRight d L).value →
    pinInput B (gcNode d L) (gcLeft d L) (unit d L) A m 2 2 2

def gcSplitStatement : Prop :=
  ∀ (d : Dim) (L : Side) (σ : Config d L) (x : Torus d L),
    grad d L σ x = gradLo d L σ x + gradHi d L σ x

def gcCancelStatement : Prop :=
  ∀ (d : Dim) (L : Side), gcDirection d L → chainFacts d L →
    (∀ σ x, grad d L σ x = gradLo d L σ x + gradHi d L σ x) →
    ∀ σ x, act (convolve (0 : Torus d L)) (phiDiff (unit d L) 0 1 σ) x = gradLo d L σ x

def gcSingleStatement : Prop :=
  ∀ (d : Dim) (L : Side) (F : Form d L) (ψ : Field d L),
    (∀ σ x, 2 * F.value σ x = ψ σ x) →
    ∀ σ x, 2 * applyChain [.conv (0 : Torus d L)] F.value σ x =
      act (convolve (0 : Torus d L)) (ψ σ) x

def gcRootStatement : Prop :=
  GeometryStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L))
    (A m : ℕ), GcExpectation p d L → chainFacts d L → nearPins B →
    extended d A m B.card 2 2 2 →
    pinInput B (gcNode d L) (gcLeft d L) (unit d L) A m 2 2 2 ∧
    ∀ i, gcJ p i B = 4 * (gcNode d L).pin p i B (gcLeft d L)

end Parisi
