module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts Main

def wcIntegrable {V : Type} (P : Ensemble V) (F : (ℕ → Spin V) → ℝ) : Prop :=
  Measurable F ∧
  (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
  Measurable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) ∧
  Integrable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure

def WCPairBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] (F : Spin V → Spin V → ℝ) (i j : ℕ),
    Measurable (fun σ : ℕ → Spin V => F (σ i) (σ j)) ∧
    ∃ C : ℝ, ∀ σ : ℕ → Spin V, ‖F (σ i) (σ j)‖ ≤ C

def WCAverageIntegrableStatement : Prop :=
  ∀ (V : Type), Measurable (replicas (X := Spin V)) →
    ∀ (P : Ensemble V) (F : (ℕ → Spin V) → ℝ), Measurable F →
      ∀ C : ℝ, (∀ σ, ‖F σ‖ ≤ C) → wcIntegrable P F

def WCPairProjectionStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : Law (Spin V)) (e : Fin 2 → ℕ),
    ((replicas G).map (fun σ => sampleAt σ e)).toMeasure =
      Measure.pi (fun _ : Fin 2 => G.toMeasure) →
    ∀ F : Spin V → Spin V → ℝ,
      Measurable (fun σ : ℕ → Spin V => sampleAt σ e) ∧
      Integrable (fun τ : Fin 2 → Spin V => F (τ 0) (τ 1)) (Measure.pi (fun _ : Fin 2 => G.toMeasure)) ∧
      (∫ σ, F (σ (e 0)) (σ (e 1)) ∂(replicas G).toMeasure) =
        ∫ τ : Fin 2 → Spin V, F (τ 0) (τ 1) ∂(Measure.pi (fun _ : Fin 2 => G.toMeasure))

def WCPairLawStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Fintype V] (P : Ensemble V) (F : Spin V → Spin V → ℝ) (i j : ℕ),
    wcIntegrable P (fun σ => F (σ i) (σ j)) ∧
    (i ≠ j → average P (fun σ => F (σ i) (σ j)) = average P (fun σ => F (σ 0) (σ 1)))

def WCWindowDiagonalStatement : Prop :=
  ∀ (V : Type) (A : Window V),
    (∀ σ i j, (window A σ i j).val = (∑ x ∈ A.val, u σ i j x) / A.val.card) →
    ∀ σ i, (window A σ i i).val = 1

def WCLabelsStatement : Prop :=
  ReplicasStatement →
  ∀ (p : Parameters) (d : Dim) (L : Side) (A : Window (Torus d L))
    (x : Torus d L) (i j : ℕ),
    wcIntegrable (finite p d L)
      (fun σ => ((window A σ i j).val - (window (neighbors x) σ i j).val)^2) ∧
    0 ≤ centerError p A x i j ∧
    (i = j → centerError p A x i j = 0) ∧
    (i ≠ j → centerError p A x i j = centerError p A x 0 1)

end Parisi
