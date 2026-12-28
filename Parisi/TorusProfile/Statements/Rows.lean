module
public import Parisi.TorusProfile.Statements.Bonds

@[expose] public section
noncomputable section
namespace Parisi

def TPRowAction {d : Dim} {L : Side} (x : Torus d L) : Prop :=
  ∀ f : Torus d L → ℝ, (∑ y, torusK d L x y * f y) =
    (∑ y ∈ (neighbors x).val, f y) / (2 * (d.val : ℝ))

def tpRowActionStatement : Prop :=
  ∀ (d : Dim) (L : Side), TPNeighbors d L → ∀ x : Torus d L, TPRowAction x

def tpRowMassStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), (neighbors x).val.card = 2 * d.val →
    TPRowAction x → (∑ y, torusK d L x y) = 1

def tpRowSquareStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), (∑ y, torusK d L x y) = 1 →
    (∑ y, torusK d L x y ^ 2) = 1 / (2 * d.val : ℝ)

def tpRowWindowStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L), (neighbors x).val.card = 2 * d.val →
    TPRowAction x →
    (∀ σ i j, (window (neighbors x) σ i j).val =
      (∑ y ∈ (neighbors x).val, u σ i j y) / (neighbors x).val.card) →
    ∀ σ i j, weighted (torusK d L x) σ i j = (window (neighbors x) σ i j).val

def tpRowsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x : Torus d L),
    (∑ y, torusK d L x y) = 1 ∧ (∑ y, torusK d L y x) = 1 ∧
    (∑ y, torusK d L x y ^ 2) = 1 / (2 * d.val : ℝ) ∧
    ∀ σ i j, weighted (torusK d L x) σ i j = (window (neighbors x) σ i j).val

end Parisi
