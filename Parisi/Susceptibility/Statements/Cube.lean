module
public import Parisi.Main.Data
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts Main

def chiPuncturedCube (d : Dim) (r : ℕ) : Finset (Lattice d) :=
  (Fintype.piFinset fun _ : Axis d => Finset.Icc (-(r : ℤ)) (r : ℤ)).erase 0

def chiCubeCardStatement : Prop :=
  ∀ (d : Dim) (r : ℕ), (chiPuncturedCube d r).card = (2 * r + 1)^d.val - 1

def chiCubeDistanceStatement : Prop :=
  ∀ (d : Dim) (r : ℕ), ∀ z ∈ chiPuncturedCube d r,
    z ≠ 0 ∧ latticeDist 0 z ≤ d.val * r

def chiNearStatement : Prop :=
  ∀ (V : Type) (D : V → V → ℕ), GraphDistance D →
    ∀ (d : Dim) (r : ℕ) (R : ℝ), (d.val : ℝ) * r ≤ R →
      ∀ x y : V, y ≠ x → D x y ≤ d.val * r → Near D R x y

def chiCubeLowerStatement : Prop :=
  ∀ (d : Dim) (r : ℕ), (2 * r)^d.val ≤ (chiPuncturedCube d r).card

def chiCubeRangeStatement : Prop :=
  GeometryStatement → ScalesStatement →
  ∀ a : ℝ, 0 < a → ∀ᶠ d : Dim in atTop,
    let r := ⌈scale d a⌉₊
    (chiPuncturedCube d r).card = (2 * r + 1)^d.val - 1 ∧
    (2 * r)^d.val ≤ (chiPuncturedCube d r).card ∧
    ∀ z ∈ chiPuncturedCube d r, Near latticeDist (scale d (a+1)) 0 z

end Parisi
