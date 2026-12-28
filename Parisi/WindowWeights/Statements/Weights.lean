module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
namespace Parisi
open Contracts Main

def wwUniform {V : Type} [DecidableEq V] (A : Window V) (y : V) : ℝ :=
  if y ∈ A.val then (A.val.card : ℝ)⁻¹ else 0

def wwWindowMassStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Window V),
    (∀ y, 0 ≤ wwUniform A y) ∧ (∑ y, wwUniform A y) = 1 ∧
      (∑ y, wwUniform A y ^ 2) = 1 / (A.val.card : ℝ)

def wwWindowActionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Window V) (f : V → ℝ),
    (∑ y, wwUniform A y * f y) = (∑ y ∈ A.val, f y) / A.val.card

def wwAbsDiffStatement : Prop :=
  ∀ (V : Type) [Fintype V] (a b : V → ℝ),
    (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) →
    (∑ y, a y) = 1 → (∑ y, b y) = 1 →
      (∑ y, |a y - b y|) ≤ 2

def wwSquareDiffStatement : Prop :=
  ∀ (V : Type) [Fintype V] (a b : V → ℝ),
    (∀ y, 0 ≤ a y) → (∀ y, 0 ≤ b y) →
      (∑ y, (a y - b y) ^ 2) ≤ (∑ y, a y ^ 2) + ∑ y, b y ^ 2

def wwWeightsStatement : Prop :=
  TorusProfileStatement →
  ∀ (d : Dim) (L : Side) (x : Torus d L) (A : Window (Torus d L)),
    let w := weightDiff A x
    (∑ y, w y) = 0 ∧ (∑ y, |w y|) ≤ 2 ∧
      (∑ y, w y ^ 2) ≤ 1 / (A.val.card : ℝ) + 1 / (2 * d.val : ℝ)

def wwDifferenceStatement : Prop :=
  TorusProfileStatement → ReplicasStatement →
  ∀ (d : Dim) (L : Side) (x : Torus d L) (A : Window (Torus d L))
    (σ : ℕ → Spin (Torus d L)) (i j : ℕ),
    (window A σ i j).val - (window (neighbors x) σ i j).val =
      weighted (weightDiff A x) σ i j

end Parisi
