module
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
namespace Parisi
open Contracts

def globalJensenColumnStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : Profile V),
    (∀ y, (∑ x, K x y) = 1) →
    ∀ (σ : ℕ → Spin V) (i j : ℕ) (r : V → ℝ),
      (∀ x, weighted (K x) σ i j = r x) →
      mean (u σ i j) = mean r

def globalJensenCenteredSquareStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → ℝ) (q : ℝ),
    (mean r - q) ^ 2 ≤ mean fun x => (r x - q) ^ 2

def globalJensenIdentityStatement : Prop :=
  TorusProfileStatement → ReplicasStatement →
  ∀ (_p : Parameters) (d : Dim) (L : Side) (i j : ℕ) (σ : ℕ → Spin (Torus d L)),
    (window (whole d L) σ i j).val =
      mean fun x => (window (neighbors x) σ i j).val

def globalJensenPointwiseStatement : Prop :=
  ∀ (d : Dim) (L : Side) (i j : ℕ) (q : UnitQ),
    (∀ σ, (window (whole d L) σ i j).val =
      mean fun x => (window (neighbors x) σ i j).val) →
    ∀ σ, ((window (whole d L) σ i j).val - q.val) ^ 2 ≤
      mean fun x => ((window (neighbors x) σ i j).val - q.val) ^ 2

end Parisi
