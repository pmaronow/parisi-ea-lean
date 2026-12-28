module

public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Contracts

def paPiEval {d : Dim} {n : ℕ} (F : (Fin n → Spin (Lattice d)) → ℝ)
    (G : Law (Spin (Lattice d))) : ℝ :=
  ∫ σ, F σ ∂Measure.pi (fun _ : Fin n => G.toMeasure)

def PaSampleLawStatement : Prop :=
  ∀ (d : Dim) (n : ℕ) (Q : Ensemble (Lattice d)),
    ∃ R : Law (Fin n → Spin (Lattice d)), ∀ F : C(Fin n → Spin (Lattice d), ℝ),
      Measurable (paPiEval F) → Integrable (paPiEval F) Q.toMeasure →
      Integrable F R.toMeasure ∧ (∫ G, paPiEval F G ∂Q.toMeasure) = ∫ σ, F σ ∂R.toMeasure

def PaCylinderContinuousStatement : Prop :=
  WeakLawsStatement →
  ∀ (d : Dim) (n : ℕ) (W : Finset (Lattice d)) (F : C(Fin n → Spin (Lattice d), ℝ)),
    (∀ σ τ, (∀ i x, x ∈ W → σ i x = τ i x) → F σ = F τ) →
    Continuous (paPiEval F) ∧ Measurable (paPiEval F) ∧
    (∀ G : Law (Spin (Lattice d)),
      Integrable F (Measure.pi (fun _ : Fin n => G.toMeasure))) ∧
    ∀ Q : Ensemble (Lattice d), Integrable (paPiEval F) Q.toMeasure

def PaSampleBoundStatement : Prop :=
  WeakLawsStatement →
  ∀ (d : Dim) (n : ℕ) (W : Finset (Lattice d)) (F : C(Fin n → Spin (Lattice d), ℝ)),
    (∀ σ τ, (∀ i x, x ∈ W → σ i x = τ i x) → F σ = F τ) →
    ∀ C : ℝ, (∀ σ, ‖F σ‖ ≤ C) →
      Continuous (paPiEval F) ∧
      (∀ Q : Ensemble (Lattice d), ‖∫ G, paPiEval F G ∂Q.toMeasure‖ ≤ C) ∧
      ∀ G, ‖paPiEval F G‖ ≤ C

def PaSinglePiStatement : Prop :=
  ∀ (d : Dim) (g : C(Spin (Lattice d), ℝ)) (G : Law (Spin (Lattice d))),
    Integrable g G.toMeasure ∧
    paPiEval (fun σ : Fin 1 → Spin (Lattice d) => g (σ 0)) G =
      ∫ s, g s ∂G.toMeasure

def PaSingleMomentStatement : Prop :=
  WeakLawsStatement →
  ∀ (d : Dim) (W : Finset (Lattice d)) (g : C(Spin (Lattice d), ℝ)),
    (∀ s t, (∀ x ∈ W, s x = t x) → g s = g t) →
    (∀ s, ‖g s‖ ≤ 1) →
    ∃ H : BoundedContinuousFunction (Law (Spin (Lattice d))) ℝ,
      ∀ G : Law (Spin (Lattice d)), H G = ∫ s, g s ∂G.toMeasure

end Parisi
