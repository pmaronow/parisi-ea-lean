module
public import Parisi.Spatial.Model

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Spatial

def siteSwapAbsRow {d : Dim} {L : Side} (x s : Torus d L) (a b : ℕ) : Test d L :=
  fun σ => |row s a b σ x|

def siteSwapMass (w : ℕ → ℕ → ℝ) : ℝ :=
  (∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, w a b) +
    (↑(4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, w a 4) +
    (↑(((4 : ℕ) + 1).choose 2) : ℝ) * w 4 (4 + 1)

def siteSwapAbsPairStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (σ : Config d L) (a b : ℕ),
    |pairScore x s σ a b| ≤ 2 * siteSwapAbsRow x s a b σ

def siteSwapTriangleStatement : Prop :=
  ∀ (P W : ℕ → ℕ → ℝ), (∀ a b, |P a b| ≤ 2 * W a b) →
    |(∑ b ∈ Finset.range 4, ∑ a ∈ Finset.range b, P a b) -
      (↑(4 : ℕ) : ℝ) * (∑ a ∈ Finset.range 4, P a 4) +
      (↑(((4 : ℕ) + 1).choose 2) : ℝ) * P 4 (4 + 1)| ≤ 2 * siteSwapMass W

def siteSwapMajorantStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (F : Test d L), UnitTest F →
    ∀ σ, |F σ * score 4 x s σ| ≤
      2 * siteSwapMass (fun a b => siteSwapAbsRow x s a b σ)

def siteSwapCountStatement : Prop :=
  ∀ (w : ℕ → ℕ → ℝ) (r : ℝ), (∀ a b, a < b → w a b = r) →
    siteSwapMass w = 32 * r

def siteSwapMassIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (W : ℕ → ℕ → X → ℝ),
    (∀ a b, Integrable (W a b) μ) →
    Integrable (fun σ => siteSwapMass (fun a b => W a b σ)) μ ∧
    (∫ σ, siteSwapMass (fun a b => W a b σ) ∂μ) =
      siteSwapMass (fun a b => ∫ σ, W a b σ ∂μ)

def siteSwapScoreIntegralStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x s : Torus d L) (F : Test d L), UnitTest F →
    ∀ μ : Measure (Config d L), Integrable (fun σ => F σ * score 4 x s σ) μ →
    (∀ a b, Integrable (siteSwapAbsRow x s a b) μ) →
    (∀ a b : ℕ, a < b → (∫ σ, siteSwapAbsRow x s a b σ ∂μ) =
      ∫ σ, siteSwapAbsRow x s 0 1 σ ∂μ) →
    |∫ σ, F σ * score 4 x s σ ∂μ| ≤ 64 * ∫ σ, siteSwapAbsRow x s 0 1 σ ∂μ

end Parisi
