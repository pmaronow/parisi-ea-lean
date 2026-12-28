module
public import Parisi.TaylorExpansion.Statements.Base

@[expose] public section
noncomputable section
namespace Parisi
open Spatial Cascade MeasureTheory

def TayLeafMassStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ),
    (∀ α, Measurable fun ω => leafMass m ω α) ∧ Measurable (totalMass m)

def TayWeightMapStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), (∀ α, Measurable fun ω => leafMass m ω α) →
    Measurable (totalMass m) → Measurable (weights m)

def TayAmbientStatement : Prop :=
  ∀ (d : Dim) (L : Side), Measurable (weights (exponent d)) ∧ IsProbabilityMeasure (ambient d L)

variable {d : Dim} {L : Side}

def tayInner (G : Env d L → Law (Spin (Torus d L))) (U : Test d L) (ω : Env d L) : ℝ :=
  ∫ σ, U σ ∂(replicas (G ω)).toMeasure

def TayCylinderStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (U : Test d L), First n U →
    Measurable U ∧ (∃ c : ℝ, ∀ σ, |U σ| ≤ c) ∧
    ∀ G : Env d L → Law (Spin (Torus d L)), Measurable G → Measurable (tayInner G U)

def tayIntegrals (d : Dim) (L : Side) : Prop :=
  ∀ G : Env d L → Law (Spin (Torus d L)), Measurable G →
    ∀ (n : ℕ) (U : Test d L), First n U →
    (∀ ω, Integrable U (replicas (G ω)).toMeasure) ∧ Integrable (tayInner G U) (ambient d L)

def TayDominatedStatement : Prop :=
  ∀ (d : Dim) (L : Side), Measurable (weights (exponent d)) ∧ IsProbabilityMeasure (ambient d L) →
    ∀ (G : Env d L → Law (Spin (Torus d L))) (U : Test d L),
      Measurable U → Measurable (tayInner G U) → (∃ c : ℝ, ∀ σ, |U σ| ≤ c) →
      (∀ ω, Integrable U (replicas (G ω)).toMeasure) ∧ Integrable (tayInner G U) (ambient d L)

def TayIntegralsStatement : Prop :=
  ∀ (d : Dim) (L : Side), tayIntegrals d L

def TayLiftStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    IsProbabilityMeasure (ambient d L) → tayIntegrals d L → tayLinear p d L

def TayLinearStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L → tayLinear p d L

end Parisi
