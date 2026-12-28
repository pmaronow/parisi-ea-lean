module
public import Parisi.Spatial.Interface
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open Filter
namespace Parisi
open Contracts Spatial

def CoherenceLengthStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L),
    0 ≤ lengthSq (z-x) ∧ lengthSq (z-x) ≤ (torusDist x z : ℝ) ^ 2

def CoherenceBeforeDecayStatement : Prop :=
  ∀ p : Parameters, ∀ᶠ d : Dim in atTop, ∀ (L : Side) (x z : Torus d L) (i j : ℕ), i ≠ j →
    average (finite p d L) (fun σ =>
      ((window (neighbors x) σ i j).val - (window (neighbors z) σ i j).val)^2) ≤
    4 * eta d ^ 2 + lengthSq (z-x) * g p d L .original

def CoherenceDisplacementStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), 0 < a → ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x z : Torus d L),
      lengthSq (z-x) * g p d L .original ≤ lengthSq (z-x) * (scale d a)⁻¹

def CoherenceMarginStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L) (a b : ℝ),
    (torusDist x z : ℝ) ≤ scale d a →
    lengthSq (z-x) * (scale d (2*a+b))⁻¹ ≤ (scale d b)⁻¹

def CoherenceBallStatement : Prop :=
  GrowingComparisonStatement → SpectralMomentsStatement → ScalesStatement →
  ∀ (p : Parameters) (a b : ℝ), 0 < a → 0 < b →
    ∀ᶠ d : Dim in atTop, ∀ (L : Side) (x z : Torus d L) (i j : ℕ), i ≠ j →
      (torusDist x z : ℝ) ≤ scale d a →
      normSq p .original (highField (z-x) i j) ≤ (scale d b)⁻¹ ∧
      normSq p .original (raw (z-x) i j) ≤ 4 * eta d ^ 2 + (scale d b)⁻¹

end Parisi
