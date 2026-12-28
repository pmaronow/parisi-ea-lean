module
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace Parisi

def SupportHarmonicStepStatement : Prop :=
  ∀ (i : ℕ) (p α a b : ℝ), 0 < p → 0 ≤ α → α ≤ a →
    p * a ≤ ((2 * (i + 1) + 1 : ℕ) : ℝ) * (a - b) →
    p * α / 3 * (1 / ((i : ℝ) + 1)) ≤ a - b

def SupportTelescopeStatement : Prop :=
  ∀ (a : ℕ → ℝ) (c : ℝ), a 1 ≤ 1 → (∀ n, 0 ≤ a n) →
    (∀ i : ℕ, c * (1 / ((i : ℝ) + 1)) ≤ a (i + 1) - a (i + 1 + 1)) →
    ∀ M : ℕ, c * (∑ i ∈ Finset.range M, 1 / ((i : ℝ) + 1)) ≤ 1

def SupportHarmonicLimitStatement : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (∀ M : ℕ, c * (∑ i ∈ Finset.range M, 1 / ((i : ℝ) + 1)) ≤ 1) → c = 0

def SupportScalarZeroStatement : Prop :=
  ∀ (a : ℕ → ℝ) (p α : ℝ), 0 < p → 0 ≤ α →
    (∀ n, α ≤ a n ∧ a n ≤ 1) →
    (∀ n : ℕ, 1 ≤ n → p * a n ≤ ((2 * n + 1 : ℕ) : ℝ) * (a n - a (n + 1))) →
    α = 0

end Parisi
