module

public import Parisi.Core.Interface
public import Parisi.Scales.Statements.Rounding

@[expose] public section
open Filter Topology
namespace Parisi
open Contracts

def scalesGeometricStatement : Prop :=
  Tendsto (fun d : Dim => ((3 : ℝ) ^ d.val)⁻¹) atTop (𝓝 0)

def scalesSideGrowthStatement : Prop :=
  ∀ N : ℕ, ∀ᶠ d : Dim in atTop, ∀ L : Side, N ≤ L.val ^ d.val

def scalesSizeStatement : Prop :=
  GeometryStatement → ∀ N : ℕ, ∀ᶠ d : Dim in atTop, ∀ L : Side,
    N ≤ (whole d L).val.card

def scalesDistanceCastStatement : Prop :=
  ∀ (d : Dim) (L : Side) (m : ℕ) (r : ℝ), m ≤ d.val * (L.val / 2) →
    (L.val : ℝ) ≤ r → (m : ℝ) ≤ (d.val : ℝ) * ⌈r⌉₊

def scalesWholeDistancesStatement : Prop :=
  GeometryStatement → ∀ a : ℝ, 0 < a → ∀ᶠ d in atTop, ∀ L : Side,
    (L.val : ℝ) ≤ scale d a → ∀ x y : Torus d L,
      (torusDist x y : ℝ) ≤ scale d (a + 1)

def scalesWholeStatement : Prop :=
  GeometryStatement → ∀ a : ℝ, 0 < a → ∀ L : Dim → Side,
    (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      Admissible (fun _ => torusDist) (fun d (_ : Fin 1) => whole d (L d))

end Parisi
