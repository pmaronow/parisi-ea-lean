module
public import Parisi.Spatial.Fields
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Contracts

variable {d : Dim} {L : Side}

def mbX (d : Dim) (L : Side) : Spatial.Field d L := row (unit d L) 0 1

def mbPower (d : Dim) (L : Side) (m : ℕ) : Spatial.Field d L :=
  fun σ x => mbX d L σ x ^ (2*m-1)

def mbCoeff (x z : Torus d L) : ℝ :=
  if z = x ∨ z = x + unit d L then 0
  else torusK d L x z - torusK d L (x + unit d L) z

def mbChange (F : Spatial.Field d L) (σ : Config d L) (x s y : Torus d L) : ℝ :=
  F σ x - swapTest y (y+s) (fun τ => F τ x) σ

def mbUnit (d : Dim) (L : Side) : Prop :=
  unit d L ≠ 0 ∧ radius (unit d L) = 1 ∧ lengthSq (unit d L) = 1 ∧
  radius (0 : Torus d L) = 0

def mbKernelRows (d : Dim) (L : Side) : Prop :=
  (∀ x : Torus d L, torusK d L x x = 0 ∧ (∑ z, torusK d L x z) = 1) ∧
  (∀ x y, torusK d L x y = torusK d L y x) ∧
  (∀ x y z, torusK d L (x+z) (y+z) = torusK d L x y)

def mbRep (d : Dim) (L : Side) : Prop :=
  ∀ (σ : Config d L) (x : Torus d L), mbX d L σ x = ∑ z, mbCoeff x z * u σ 0 1 z

def mbCoeffBounds (d : Dim) (L : Side) : Prop :=
  ∀ x : Torus d L, (∑ z, |mbCoeff x z|) ≤ 2 ∧
    ∀ z, |mbCoeff x z| ≤ (2 * (d.val:ℝ))⁻¹

def mbChanges (d : Dim) (L : Side) : Prop :=
  ∀ (σ : Config d L) (x s : Torus d L),
    (∀ y, |mbChange (mbX d L) σ x s y| ≤ 2 / d.val) ∧
    (∑ y, mbChange (mbX d L) σ x s y ^ 2) ≤ 16 / d.val

def MbUnitStatement : Prop := ∀ d L, mbUnit d L

def MbKernelRowsStatement : Prop := GeometryStatement → ∀ d L, mbKernelRows d L

def MbRepStatement : Prop := ∀ d L, mbUnit d L → mbKernelRows d L → mbRep d L

def MbCoeffBoundsStatement : Prop := ∀ d L, mbKernelRows d L → mbCoeffBounds d L

def MbXBoundStatement : Prop := ∀ d L, mbRep d L → mbCoeffBounds d L →
  ∀ σ x, |mbX d L σ x| ≤ 2

def MbMoveStatement : Prop := ∀ d L, mbKernelRows d L →
  ∀ σ x, mbX d L (move σ x) 0 = mbX d L σ x

def MbSwapStatement : Prop := ∀ d L, mbRep d L →
  ∀ (σ : Config d L) (x s y : Torus d L),
    mbChange (mbX d L) σ x s y =
      (mbCoeff x y - mbCoeff x (y+s)) * (u σ 0 1 y - u σ 0 1 (y+s))

def MbEnergyStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L) (v : Vec d L),
    mbCoeffBounds d L →
    (∀ y, v y = (mbCoeff x y - mbCoeff x (y+s)) * (u σ 0 1 y - u σ 0 1 (y+s))) →
    (∀ y, |v y| ≤ 2 / d.val) ∧ (∑ y, v y ^ 2) ≤ 16 / d.val

def MbChangesStatement : Prop := GeometryStatement → ∀ d L, mbChanges d L

def MbDiffPowerStatement : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ a b : ℝ,
    |a^(2*m-1) - b^(2*m-1)| ≤
      8^m * |a-b| * (|a|^(2*m-2) + |a-b|^(2*m-2))

def MbFactorStatement : Prop :=
  ∀ (d : Dim) (m : ℕ), 4 ≤ m → ∀ a b : ℝ, |a-b| ≤ 2 / d.val →
    |a^(2*m-1) - b^(2*m-1)| ≤
      8^m * |a-b| * (|a|^(2*m-2) + |a-b|^(2*m-2)) →
    |a^(2*m-1) - b^(2*m-1)| ≤
      32^m * (|a|^(2*m-2) + (1 / (d.val:ℝ))^(2*m-2)) * |a-b|

def MbSquareRootStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (v f : Vec d L) (B : ℝ), 4 ≤ m → 0 ≤ B →
    (∑ y, v y ^ 2) ≤ 16 / d.val →
    (∀ y, |f y| ≤ 32^m * B * |v y|) →
    Real.sqrt (∑ y, f y ^ 2) ≤ 128^m * Real.rpow d.val ((-1:ℝ)/2) * B

def mbPoint (d : Dim) (L : Side) (m : ℕ) : Prop :=
  ∀ (σ : Config d L) (x s : Torus d L),
    Real.sqrt (∑ y, mbChange (mbPower d L m) σ x s y ^ 2) ≤
      128^m * Real.rpow d.val ((-1:ℝ)/2) *
        (|mbX d L σ x|^(2*m-2) + (1 / (d.val:ℝ))^(2*m-2))

def MbPointStatement : Prop := GeometryStatement → ∀ d L m, 4 ≤ m → mbPoint d L m

def mbRows (d : Dim) (L : Side) : Prop :=
  mbUnit d L ∧ mbRep d L ∧ (∀ σ x, |mbX d L σ x| ≤ 2) ∧
  (∀ σ x, mbX d L (move σ x) 0 = mbX d L σ x) ∧ ∀ m, 4 ≤ m → mbPoint d L m

def MbRowsStatement : Prop := GeometryStatement → ∀ d L, mbRows d L

end Parisi
