module
public import Parisi.Main.Interface
public import Parisi.WindowCoupling.Statements.Radius
public import Parisi.WindowCoupling.Statements.Labels

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Parisi
open Contracts Main

def WCMomentStatement : Prop :=
  ∀ Λ : Law Arr, Measurable (pairTest Subtype.val .same) ∧
    Integrable (pairTest Subtype.val .same) Λ.toMeasure ∧
    0 ≤ pairMoment Λ .same ∧ pairMoment Λ .same ≤ 1

def WCReciprocalStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
    ∀ n d : ℕ, N ≤ n → N ≤ d →
      0 ≤ 1 / (n : ℝ) + 1 / (2 * d : ℝ) ∧ 1 / (n : ℝ) + 1 / (2 * d : ℝ) < δ / 2

def WCMixedControlStatement : Prop :=
  ReplicasStatement →
  ∀ (p : Parameters) (Λ : Law Arr), MixedLaw p Λ →
    ∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop,
      ∀ (L : Side) (A : Window (Torus d L)) (x : Torus d L),
        wcInRange A x (scale d (b+1)) →
        ∀ y z, weightDiff A x y ≠ 0 → weightDiff A x z ≠ 0 → y ≠ z →
          wcIntegrable (finite p d L) (fun σ => u σ 0 1 y * u σ 0 1 z) ∧
          |mixed (finite p d L) y z .same - pairMoment Λ .same| ≤ ε

def WCUniformCutoffStatement : Prop :=
  WindowWeightsStatement → ReplicasStatement →
  ∀ (p : Parameters) (Λ : Law Arr), MixedLaw p Λ →
    ∀ b : ℝ, 0 < b → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧ ∀ᶠ d in atTop,
      ∀ (L : Side) (A : Window (Torus d L)) (x : Torus d L),
        N ≤ A.val.card → wcInRange A x (scale d (b+1)) →
        0 ≤ centerError p A x 0 1 ∧ centerError p A x 0 1 < δ

def WCBaseLimitStatement : Prop :=
  WindowWeightsStatement → ReplicasStatement →
  ∀ (p : Parameters) (Λ : Law Arr), MixedLaw p Λ →
    ∀ {k : ℕ} (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d)))
      (x : ∀ d, Torus d (L d)) (b : ℝ), 0 < b →
      (∀ N : ℕ, ∀ᶠ d in atTop, ∀ l, N ≤ (A d l).val.card) →
      (∀ᶠ d in atTop, ∀ l, wcInRange (A d l) (x d) (scale d (b+1))) →
      ∀ l, Tendsto (fun d => centerError p (A d l) (x d) 0 1) atTop (𝓝 0)

def WCAllLabelsLimitStatement : Prop :=
  ReplicasStatement →
  ∀ (p : Parameters) {k : ℕ} (L : Dim → Side) (A : ∀ d, Fin k → Window (Torus d (L d)))
    (x : ∀ d, Torus d (L d)),
    (∀ l, Tendsto (fun d => centerError p (A d l) (x d) 0 1) atTop (𝓝 0)) →
    ∀ l i j, Tendsto (fun d => centerError p (A d l) (x d) i j) atTop (𝓝 0)

end Parisi
