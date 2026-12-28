module
public import Parisi.Susceptibility.Statements.Cube
public import Parisi.Susceptibility.Statements.Estimates

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts Main

def chiCubeMassStatement : Prop :=
  GeometryStatement → ScalesStatement →
  ∀ a c : ℝ, 0 < a → 0 < c → ∀ᶠ d : Dim in atTop,
    let S := chiPuncturedCube d ⌈scale d a⌉₊
    scale d a ^ d.val ≤ (S.card : ℝ) * c ∧
    ∀ z ∈ S, Near latticeDist (scale d (a+1)) 0 z

def chiLatticeFloorStatement : Prop :=
  ∀ (p : Parameters) (b : ℝ) (d : Dim), 0 < variance p →
    InfinitePairControl p b (variance p/6) d →
    ∀ (P : Periodic p d) (S : Finset (Lattice d)),
      (∀ z ∈ S, Near latticeDist (scale d b) 0 z) →
        ENNReal.ofReal ((S.card : ℝ) * (variance p/6)) ≤ latticeChi P

def chiLatticeStatement : Prop :=
  GeometryStatement → ScalesStatement →
  ∀ (p : Parameters) (a : ℝ), 0 < a → 0 < variance p →
    ∀ᶠ d : Dim in atTop,
      InfinitePairControl p (a+1) (variance p/6) d →
        ∀ P : Periodic p d, ENNReal.ofReal (scale d a ^ d.val) ≤ latticeChi P

end Parisi
