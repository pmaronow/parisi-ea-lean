module
public import Parisi.Core.Limits

@[expose] public section
open Filter Topology
namespace Parisi

def uniformLimitsDetectionStatement : Prop :=
  ∀ (I : Dim → Type) (r : ∀ d, I d → ℝ) (b ε : ℝ), 0 < ε →
    ∃ y : Dim → ℝ,
      (∀ d, Nonempty (I d) → ∃ i, y d = r d i) ∧
      (∀ d, |y d - b| ≤ ε → ∀ i, |r d i - b| ≤ ε)

def uniformLimitsAlongStatement : Prop :=
  ∀ (I : Dim → Type) (r : ∀ d, I d → ℝ) (b : ℝ), UniformLimit r b →
    ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i, y d = r d i) → Tendsto y atTop (𝓝 b)

def uniformLimitsFailureStatement : Prop :=
  ∀ (I : Dim → Type) (r : ∀ d, I d → ℝ) (b : ℝ),
    (∀ᶠ d in atTop, Nonempty (I d)) → ¬ UniformLimit r b →
    ∃ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i, y d = r d i) ∧ ¬ Tendsto y atTop (𝓝 b)

def uniformLimitsSelectionStatement : Prop :=
  ∀ (I : Dim → Type) (r : ∀ d, I d → ℝ) (b : ℝ),
    (∀ᶠ d in atTop, Nonempty (I d)) →
    (UniformLimit r b ↔ ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i, y d = r d i) →
      Tendsto y atTop (𝓝 b))

end Parisi
