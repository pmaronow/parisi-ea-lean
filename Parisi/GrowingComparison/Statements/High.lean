module
public import Parisi.GrowingComparison.Statements.Expectation
public import Parisi.Spatial.Series

@[expose] public section
noncomputable section
namespace Parisi
open Spatial

variable {d : Dim} {L : Side}

def gcRow (d : Dim) (L : Side) : Vec d L :=
  mul (high d L) (fun x y => torusK d L x y - torusK d L (x + unit d L) y) 0

def gcOut (B : Finset (Torus d L)) : Test d L :=
  fun σ => ∑ y ∈ Bᶜ, gcRow d L y * u σ 0 1 y

def gcSquare (F : Test d L) : Test d L := fun σ => F σ ^ 2

def gcH (d : Dim) (L : Side) : Test d L := fun σ => gradHi d L σ 0

def gcQ (p : Parameters) (i : System) (B : Finset (Torus d L)) : ℝ :=
  expect p i B (gcSquare (gcH d L))

def gcFloor (d : Dim) (m : ℕ) : ℝ := Real.rpow d.val (-(m : ℝ))

def gcRowIdentityStatement : Prop :=
  ∀ (d : Dim) (L : Side) (σ : Config d L),
    gcH d L σ = ∑ y, gcRow d L y * u σ 0 1 y

def gcTruncateStatement : Prop :=
  ∀ (d : Dim) (L : Side) (v : Vec d L) (B : Finset (Torus d L)) (σ : Config d L),
    ((∑ y, v y * u σ 0 1 y) - ∑ y ∈ Bᶜ, v y * u σ 0 1 y) ^ 2 ≤
      (B.card : ℝ) * sizeSq v

def gcRowSizeStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), spectralFacts p d L .original →
    sizeSq (gcRow d L) ≤ 4 * rho d L

def gcDeleteStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), spectralFacts p d L .original →
    ∀ (B : Finset (Torus d L)) (σ : Config d L),
      (gcH d L σ - gcOut B σ)^2 ≤ 4 * ((B.card : ℝ) * rho d L)

def gcExteriorStatement : Prop :=
  ∀ (d : Dim) (L : Side) (B : Finset (Torus d L)),
    eligible 2 (gcSquare (gcOut B)) B

def gcFieldsAtZero (d : Dim) (L : Side) : Prop :=
  First 2 (fun σ => grad d L σ 0) ∧ First 2 (fun σ => gradLo d L σ 0) ∧ First 2 (gcH d L)

def gcFieldsStatement : Prop := ∀ (d : Dim) (L : Side), gcFieldsAtZero d L

def gcExteriorCostStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (i : System) (B : Finset (Torus d L))
    (U : ℝ) (F : Test d L), pinLaw p U i B → unit d L ≠ 0 → eligible 2 F B →
    expect p i B F ≤ pinCost U B.card 2 0 * expect p i ∅ F ∧
    expect p i ∅ F ≤ pinCost U B.card 2 0 * expect p i B F

def gcRestoreStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), GcExpectation p d L →
    ∀ (i : System) (B : Finset (Torus d L)) (F G : Test d L) (r : ℝ),
      First 2 (gcSquare F) → First 2 (gcSquare G) →
      (∀ σ, (F σ - G σ)^2 ≤ 4 * r) →
      expect p i B (gcSquare F) ≤ 2 * expect p i B (gcSquare G) + 8 * r ∧
      expect p i B (gcSquare G) ≤ 2 * expect p i B (gcSquare F) + 8 * r

def gcSquareCostStatement : Prop :=
  ∀ (x y u v P K r e : ℝ), 0 ≤ y → 0 ≤ P → P ≤ K → 0 ≤ r → r ≤ e^2 →
    (16*K+8)*e^2 ≤ e → x ≤ 2*u+8*r → u ≤ P*v → v ≤ 2*y+8*r →
    x ≤ 4*K*y+e

def gcFloorCostStatement : Prop :=
  ∀ (d : Dim) (m : ℕ) (K : ℝ), 24 ≤ (d.val : ℝ) → 4 ≤ m → K ≤ d.val →
    (16*K+8) * gcFloor d m ^ 2 ≤ gcFloor d m

def gcHighBounds (p : Parameters) (B : Finset (Torus d L)) (K e : ℝ) : Prop :=
  ∀ i : System, gcQ p i B ≤ 4*K*g p d L i+e ∧ g p d L i ≤ 4*K*gcQ p i B+e

def gcHighTransferStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (B : Finset (Torus d L)) (U K : ℝ) (m : ℕ),
    GcExpectation p d L → spectralFacts p d L .original → unit d L ≠ 0 →
    (∀ i, pinLaw p U i B) → 24 ≤ (d.val : ℝ) → 4 ≤ m → K ≤ d.val →
    pinCost U B.card 2 0 ≤ K → (B.card : ℝ) * rho d L ≤ gcFloor d m ^ 2 →
    gcHighBounds p B K (gcFloor d m)

end Parisi
