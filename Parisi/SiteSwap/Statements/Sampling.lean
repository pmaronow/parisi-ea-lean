module
public import Parisi.SiteSwap.Statements.Score
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial Contracts

def siteSwapCylinderStatement : Prop :=
  ∀ (d : Dim) (L : Side) (n : ℕ) (F : Test d L), First n F →
    Measurable F ∧ ∀ ν : Law (Config d L), Integrable F ν.toMeasure

def siteSwapMixtureStatement : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : Ω → Law X), Measurable k →
    ∃ ν : Law X, ∀ F : X → ℝ, Measurable F → Integrable F ν.toMeasure →
      Measurable (fun ω => ∫ σ, F σ ∂(k ω).toMeasure) ∧
      Integrable (fun ω => ∫ σ, F σ ∂(k ω).toMeasure) μ ∧
      (∫ σ, F σ ∂ν.toMeasure) = ∫ ω, ∫ σ, F σ ∂(k ω).toMeasure ∂μ

def siteSwapRepresentationStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side), auxFacts p d L →
    ∀ K : Mat d L, ∃ ν : Law (Config d L), ∀ (n : ℕ) (F : Test d L), First n F →
      Integrable F ν.toMeasure ∧ (∫ σ, F σ ∂ν.toMeasure) =
        markedAverage p K (amp d L .original ∅) ∅ (fun _ => F)

def siteSwapPairSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (n a b : ℕ), a < n → b < n →
    First n (siteSwapAbsRow x s a b) ∧ First n (fun σ => pairScore x s σ a b)

def siteSwapScoreSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (n : ℕ),
    (∀ a b : ℕ, a < n + 2 → b < n + 2 → First (n + 2) (fun σ => pairScore x s σ a b)) →
    First (n + 2) (score n x s)

def siteSwapPairEvalStatement : Prop :=
  ReplicasStatement → ∀ (X : Type) [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    (G : Law X) (a b : ℕ), a < b → ∀ g : X → X → ℝ,
      (∫ σ, g (σ a) (σ b) ∂(replicas G).toMeasure) =
        ∫ σ, g (σ 0) (σ 1) ∂(replicas G).toMeasure

def siteSwapRowRelabelStatement : Prop :=
  ReplicasStatement → ∀ (p : Parameters) (d : Dim) (L : Side) (K : Mat d L)
    (x s : Torus d L) (a b : ℕ), a < b →
      markedAverage p K (amp d L .original ∅) ∅ (fun _ => siteSwapAbsRow x s a b) =
      markedAverage p K (amp d L .original ∅) ∅ (fun _ => siteSwapAbsRow x s 0 1)

def siteSwapSignedSlotsStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (F : Test d L), First 4 F →
    First 6 (fun σ => F σ * score 4 x s σ)

end Parisi
