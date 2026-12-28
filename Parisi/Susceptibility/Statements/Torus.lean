module
public import Parisi.Main.Interface
public import Parisi.Susceptibility.Statements.Cube
public import Parisi.Susceptibility.Statements.Estimates

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts Main

def chiTorusSizeStatement : Prop :=
  ∀ (d : Dim) (L : Side), Fintype.card (Torus d L) = L.val ^ d.val →
    (Fintype.card (Torus d L) : ℝ) = (L.val : ℝ)^d.val ∧
    0 < (L.val : ℝ)^d.val ∧ (3 : ℝ)^d.val ≤ (L.val : ℝ)^d.val

def chiTorusRangeStatement : Prop :=
  GeometryStatement → ScalesStatement →
  ∀ a : ℝ, 0 < a → ∀ᶠ d : Dim in atTop,
    ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      ∀ z : Torus d L, z ≠ 0 → Near torusDist (scale d (a+1)) 0 z

def chiTorusBudgetStatement : Prop :=
  GeometryStatement →
  ∀ w ε : ℝ, 0 < ε → ∀ᶠ d : Dim in atTop, ∀ L : Side,
    (Fintype.card (Torus d L) : ℝ) = (L.val : ℝ)^d.val ∧
    0 < (L.val : ℝ)^d.val ∧ 1 + |w| ≤ (L.val : ℝ)^d.val * (ε/2)

def chiTorusOriginStatement : Prop :=
  CorrelationAlgebraStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (w : ℝ),
    |corrSq (finite p d L) 0 0 - w| ≤ 1 + |w|

def chiDensityStatement : Prop :=
  GeometryStatement → ScalesStatement → CorrelationAlgebraStatement →
  ∀ (p : Parameters) (a : ℝ), 0 < a →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : Dim in atTop,
      FinitePairControl p (a+1) (ε/2) d →
        ∀ L : Side, (L.val : ℝ) ≤ scale d a →
          |torusChi p d L / (L.val : ℝ)^d.val - variance p / 3| ≤ ε

end Parisi
