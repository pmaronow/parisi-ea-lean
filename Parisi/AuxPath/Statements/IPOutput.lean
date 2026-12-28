module

public import Parisi.Spatial.Path

@[expose] public section
noncomputable section

open MeasureTheory
namespace Parisi
open Spatial

def auxPathIPLogStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Spin (Torus d L) → ℝ) (s : ℝ),
    Integrable (fun τ : Tree d L => Real.log (∫ α,
      partition (fun σ => H σ + twist (fun _ => s) (leafField τ α) σ) ∂τ.1.toMeasure))
      (treeLaw d L) ∧
    (∫ τ : Tree d L, Real.log (∫ α,
      partition (fun σ => H σ + twist (fun _ => s) (leafField τ α) σ) ∂τ.1.toMeasure)
      ∂treeLaw d L) = backward H s (depth d) 0

def auxPathIPDerivativeStatement : Prop :=
  ∀ (d : Dim) (L : Side) (H : Spin (Torus d L) → ℝ) (s : ℝ)
      (F : Spatial.Path d L → Spin (Torus d L) → ℝ),
    Measurable (fun w : Spatial.Path d L × Spin (Torus d L) => F w.1 w.2) →
    (∀ z σ, |F z σ| ≤ 1) →
    (∫ τ : Tree d L,
      (∫ α, ∑ σ, Real.exp (H σ + twist (fun _ => s) (leafField τ α) σ) *
        F (Cascade.pathMarks α τ.2) σ ∂τ.1.toMeasure) /
      (∫ α, partition (fun σ => H σ + twist (fun _ => s) (leafField τ α) σ) ∂τ.1.toMeasure)
      ∂treeLaw d L) =
      deriv (fun t : ℝ => ∫ τ : Tree d L, Real.log (∫ α,
        partition (fun σ => H σ + twist (fun _ => s) (leafField τ α) σ +
          t * F (Cascade.pathMarks α τ.2) σ) ∂τ.1.toMeasure) ∂treeLaw d L) 0

end Parisi
