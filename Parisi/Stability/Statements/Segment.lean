module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open scoped NNReal

def stabilityDensityFloorStatement : Prop :=
  ∀ (v : ℝ≥0), v ≠ 0 → ∀ a b : ℝ, a ≤ b →
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ gaussianPDFReal 0 v x

def stabilityDensityComparisonStatement : Prop :=
  ∀ (v : ℝ≥0), v ≠ 0 → ∀ a b c : ℝ,
    (∀ x ∈ Icc a b, c ≤ gaussianPDFReal 0 v x) →
    ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ 2) →
      c * (∫ x in Ioc a b, g x ^ 2) ≤ (∫ x, g x ^ 2 ∂gaussianReal 0 v)

def stabilityIntervalSquareStatement : Prop :=
  ∀ (a b : ℝ), a ≤ b → ∀ g : ℝ → ℝ, Continuous g →
    (∫ x in Ioc a b, g x) ^ 2 ≤ (b-a) * ∫ x in Ioc a b, g x ^ 2

def stabilitySegmentStatement : Prop :=
  ∀ (v : ℝ≥0), v ≠ 0 → ∀ a b : ℝ, a ≤ b →
    ∃ c : ℝ, 0 < c ∧ ∀ H g : ℝ → ℝ,
      (∀ x, HasDerivAt H (g x) x) → Continuous g → (∀ x, |g x| ≤ 2) →
        c * (H b - H a) ^ 2 ≤ (b-a) * (∫ x, g x ^ 2 ∂gaussianReal 0 v)

def stabilitySquareSqueezeStatement : Prop :=
  ∀ (c L : ℝ), 0 < c → ∀ x e : ℕ → ℝ,
    (∀ n, c * (x n) ^ 2 ≤ L * e n) → Tendsto e atTop (𝓝 0) → Tendsto x atTop (𝓝 0)

def stabilityOrderedOscillationStatement : Prop :=
  ∀ (v : ℝ≥0), v ≠ 0 → ∀ H g : ℕ → ℝ → ℝ,
    (∀ n x, HasDerivAt (H n) (g n x) x) →
    (∀ n, Continuous (g n) ∧ ∀ x, |g n x| ≤ 2) →
    Tendsto (fun n => ∫ x, g n x ^ 2 ∂gaussianReal 0 v) atTop (𝓝 0) →
    ∀ a b : ℝ, a ≤ b → Tendsto (fun n => H n b - H n a) atTop (𝓝 0)

def stabilityOscillationStatement : Prop :=
  ∀ (v : ℝ≥0), v ≠ 0 → ∀ H g : ℕ → ℝ → ℝ,
    (∀ n x, HasDerivAt (H n) (g n x) x) →
    (∀ n, Continuous (g n) ∧ ∀ x, |g n x| ≤ 2) →
    Tendsto (fun n => ∫ x, g n x ^ 2 ∂gaussianReal 0 v) atTop (𝓝 0) →
    ∀ h : ℝ, Tendsto (fun n => H n h - H n 0) atTop (𝓝 0)

end Parisi
