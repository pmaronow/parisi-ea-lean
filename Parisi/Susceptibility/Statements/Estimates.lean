module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
open Filter
namespace Parisi

def chiPowerBudgetStatement : Prop :=
  ∀ b c B : ℝ, 1 < b → 0 < c → ∀ᶠ d : ℕ+ in atTop, B ≤ b^d.val * c

def chiScaledCountStatement : Prop :=
  ∀ (n r k : ℕ) (s : ℝ), 0 ≤ s → s ≤ (r : ℝ) → (2 * r)^n ≤ k →
    s^n * (2 : ℝ)^n ≤ (k : ℝ)

def chiScaledMassStatement : Prop :=
  ∀ (n r k : ℕ) (s c : ℝ), 0 ≤ s → s ≤ (r : ℝ) → (2 * r)^n ≤ k →
    0 ≤ c → 1 ≤ (2 : ℝ)^n * c → s^n ≤ (k : ℝ) * c

def chiFiniteFloorStatement : Prop :=
  ∀ (V : Type) (S : Finset V) (f : V → ℝ) (c : ℝ), 0 ≤ c →
    (∀ z ∈ S, c ≤ f z) →
      ENNReal.ofReal ((S.card : ℝ) * c) ≤ ∑ z ∈ S, ENNReal.ofReal (f z)

def chiSeriesFloorStatement : Prop :=
  ∀ (V : Type) (S : Finset V) (f : V → ℝ) (c : ℝ), 0 ≤ c →
    (∀ z ∈ S, c ≤ f z) →
      ENNReal.ofReal ((S.card : ℝ) * c) ≤ ∑' z, ENNReal.ofReal (f z)

def chiCenterStatement : Prop :=
  ∀ (V : Type) [Fintype V] (f : V → ℝ) (N w : ℝ),
    (Fintype.card V : ℝ) = N → 0 < N →
      |(∑ z, f z) / N - w| = |∑ z, (f z - w)| / N

def chiExceptionStatement : Prop :=
  ∀ (V : Type) [Fintype V] (o : V) (g : V → ℝ) (δ B : ℝ), 0 ≤ δ →
    |g o| ≤ B → (∀ z, z ≠ o → |g z| ≤ δ) →
      |∑ z, g z| ≤ B + (Fintype.card V : ℝ) * δ

def chiMeanStatement : Prop :=
  ∀ (V : Type) [Fintype V] (o : V) (f : V → ℝ) (N w ε B : ℝ),
    (Fintype.card V : ℝ) = N → 0 < N → 0 < ε →
    B ≤ N * (ε/2) → |f o - w| ≤ B → (∀ z, z ≠ o → |f z - w| ≤ ε/2) →
      |(∑ z, f z) / N - w| ≤ ε

end Parisi
