module
public import Parisi.Spatial.Transfer

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

def CoherenceFirstTableStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧ ∃ C : ℝ, ∀ σ, ‖F σ‖ ≤ C

def CoherenceKernelIntegralStatement : Prop :=
  ∀ (d : Dim) (L : Side), Measurable (replicas (X := Spin (Torus d L))) →
    ∀ (F : Test d L) (C : ℝ), Measurable F → (∀ σ, ‖F σ‖ ≤ C) →
    (∀ G : Law (Spin (Torus d L)), Integrable F (replicas G).toMeasure) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (G : Ω → Law (Spin (Torus d L))), Measurable G →
      Measurable (fun ω => ∫ σ, F σ ∂(replicas (G ω)).toMeasure) ∧
      Integrable (fun ω => ∫ σ, F σ ∂(replicas (G ω)).toMeasure) μ

def CoherenceFirstIntegralStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧
    (∀ G : Law (Spin (Torus d L)), Integrable F (replicas G).toMeasure) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (G : Ω → Law (Spin (Torus d L))), Measurable G →
      Measurable (fun ω => ∫ σ, F σ ∂(replicas (G ω)).toMeasure) ∧
      Integrable (fun ω => ∫ σ, F σ ∂(replicas (G ω)).toMeasure) μ

def CoherenceIntegrals {d : Dim} {L : Side} (p : Parameters) (F : Test d L) : Prop :=
  let K := (auxSpin p (torusK d L) (amp d L .original ∅)).conditionPlus ∅
  let f := fun G : Law (Spin (Torus d L)) => ∫ σ, F σ ∂(replicas G).toMeasure
  Measurable F ∧ (∀ G : Law (Spin (Torus d L)), Integrable F (replicas G).toMeasure) ∧
  Measurable f ∧ Integrable f (finite p d L).toMeasure ∧
  Measurable K ∧ Measurable (f ∘ K) ∧ Integrable (f ∘ K) (ambient d L)

def CoherenceOriginalStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    CoherenceIntegrals p F ∧ expect p .original ∅ F = average (finite p d L) F

end Parisi
