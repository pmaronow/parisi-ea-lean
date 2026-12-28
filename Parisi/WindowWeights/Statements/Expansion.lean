module
public import Parisi.Main.Data
public import Parisi.WindowWeights.Statements.Integrals

@[expose] public section
noncomputable section
namespace Parisi
open Contracts Main MeasureTheory

def wwSiteProductsStatement : Prop :=
  ∀ (V : Type) (y z : V),
    Measurable (fun σ : ℕ → Spin V => u σ 0 1 y * u σ 0 1 z) ∧
      ∀ σ : ℕ → Spin V, |u σ 0 1 y * u σ 0 1 z| ≤ 1

def wwSquareExpansionStatement : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℝ) (σ : ℕ → Spin V),
    (weighted w σ 0 1) ^ 2 =
      wwPairSum w (fun y z τ => u τ 0 1 y * u τ 0 1 z) σ

def wwUnitDiagonalStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (y : V), mixed P y y .same = 1

def wwWeightedExpansionStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Fintype V] (P : Ensemble V) (w : V → ℝ),
    let F := fun σ => (weighted w σ 0 1) ^ 2
    Measurable F ∧ (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
    Measurable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) ∧
    Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure ∧
    average P F = ∑ y, ∑ z, w y * w z * mixed P y z .same

def wwExpansionStatement : Prop :=
  TorusProfileStatement → ReplicasStatement →
  ∀ (d : Dim) (L : Side) (x : Torus d L) (A : Window (Torus d L)) (p : Parameters),
    let w := weightDiff A x
    centerError p A x 0 1 =
      ∑ y, ∑ z, w y * w z * mixed (finite p d L) y z .same

end Parisi
