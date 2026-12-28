module
public import Parisi.Core.Limits

@[expose] public section
open Filter Topology
namespace Parisi

def uniformLimitsSideSequencesStatement : Prop :=
  ∀ (r : Dim → Side → ℝ) (a b : ℝ),
    ((∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      Tendsto (fun d => r d (L d)) atTop (𝓝 b)) ↔
    ∀ y : Dim → ℝ, (∀ᶠ d in atTop, ∃ i : smallSides d a, y d = r d i.val) →
      Tendsto y atTop (𝓝 b))

def uniformLimitsSidesStatement : Prop :=
  ∀ (r : Dim → Side → ℝ) (a b : ℝ), (∀ᶠ d in atTop, 3 ≤ scale d a) →
    ((∀ L : Dim → Side, (∀ᶠ d in atTop, ((L d).val : ℝ) ≤ scale d a) →
      Tendsto (fun d => r d (L d)) atTop (𝓝 b)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |r d L - b| ≤ ε))

def uniformLimitsFiniteImageStatement : Prop :=
  ∀ (g : Side → ℝ) (c : ℝ),
    {v : ℝ | ∃ L : Side, (L.val : ℝ) ≤ c ∧ v = g L}.Finite

def uniformLimitsSupBoundStatement : Prop :=
  ∀ (g : Side → ℝ) (c b ε : ℝ), 3 ≤ c →
    BddAbove {v : ℝ | ∃ L : Side, (L.val : ℝ) ≤ c ∧ v = |g L - b|} →
    ((∀ L : Side, (L.val : ℝ) ≤ c → |g L - b| ≤ ε) ↔
      |sSup {v : ℝ | ∃ L : Side, (L.val : ℝ) ≤ c ∧ v = |g L - b|} - 0| ≤ ε)

def uniformLimitsSupremumStatement : Prop :=
  ∀ (r : Dim → Side → ℝ) (a b : ℝ), (∀ᶠ d in atTop, 3 ≤ scale d a) →
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ L : Side, (L.val : ℝ) ≤ scale d a →
      |r d L - b| ≤ ε) ↔
    Tendsto (fun d => sSup {v : ℝ | ∃ L : Side, (L.val : ℝ) ≤ scale d a ∧ v = |r d L - b|})
      atTop (𝓝 0))

end Parisi
