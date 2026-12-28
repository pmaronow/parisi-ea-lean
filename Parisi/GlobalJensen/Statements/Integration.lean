module
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts

def globalJensenWindowTestStatement : Prop :=
  ∀ (V : Type) [Countable V] (A : Window V), Continuous (window A) →
    ∀ (i j : ℕ) (q : UnitQ),
      let F := fun σ : ℕ → Spin V => ((window A σ i j).val - q.val) ^ 2
      Measurable F ∧ ∀ σ, ‖F σ‖ ≤ 4

def globalJensenReplicaBoundedStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X], Measurable (replicas (X := X)) →
    ∀ (P : Law (Law X)) (F : (ℕ → X) → ℝ) (C : ℝ), 0 ≤ C →
      Measurable F → (∀ σ, ‖F σ‖ ≤ C) →
      (∀ G : Law X, Integrable F (replicas G).toMeasure) ∧
      Measurable (fun G : Law X => ∫ σ, F σ ∂(replicas G).toMeasure) ∧
      Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure

def globalJensenIntegralMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (Ω : Type) [MeasurableSpace Ω]
    (μ : Law Ω) (f : Ω → ℝ) (g : V → Ω → ℝ),
    Integrable f μ.toMeasure → (∀ x, Integrable (g x) μ.toMeasure) →
    (∀ ω, f ω ≤ mean fun x => g x ω) →
    (∫ ω, f ω ∂μ.toMeasure) ≤ mean fun x => ∫ ω, g x ω ∂μ.toMeasure

def globalJensenIntegrableStatement : Prop :=
  ReplicasStatement →
  ∀ (V : Type) [Countable V] (P : Ensemble V) (A : Window V) (i j : ℕ) (q : UnitQ),
    let F := fun σ : ℕ → Spin V => ((window A σ i j).val - q.val) ^ 2
    (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
    Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure

def globalJensenAverageStatement : Prop :=
  ReplicasStatement →
  ∀ (d : Dim) (L : Side) (i j : ℕ) (q : UnitQ) (P : Ensemble (Torus d L)),
    (∀ σ, (window (whole d L) σ i j).val =
      mean fun x => (window (neighbors x) σ i j).val) →
    average P (fun σ => ((window (whole d L) σ i j).val - q.val) ^ 2) ≤
      mean fun x => average P (fun σ => ((window (neighbors x) σ i j).val - q.val) ^ 2)

def globalJensenMeanBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → ℝ) (b : ℝ),
    (∀ x, r x ≤ b) → mean r ≤ b

end Parisi
