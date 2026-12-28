module
public import Parisi.CavityApproximation.Statements.FiniteDerivative
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caQuot (f : ℝ → ℝ) (x u : ℝ) : ℝ := (f (x+u) - f x)/u

def caQuadUpperStatement : Prop :=
  ∀ (f : ℝ → ℝ) (x : ℝ), Differentiable ℝ f →
    (∀ s, x ≤ s → deriv f s ≤ s-x) → ∀ u : ℝ, 0 < u → f (x+u) - f x ≤ u^2/2

def caForwardStatement : Prop :=
  caQuadUpperStatement → ∀ f : ℝ → ℝ, caRegular f → ∀ x u : ℝ, 0 < u →
    |caQuot f x u - deriv f x| ≤ u/2

def caSlopeCompareStatement : Prop :=
  ∀ (f g : ℝ → ℝ) (x u r : ℝ), 0 < u →
    |caQuot f x u - deriv f x| ≤ u/2 → |caQuot g x u - deriv g x| ≤ u/2 →
    |f (x+u) - g (x+u)| ≤ r → |f x - g x| ≤ r →
    |deriv f x - deriv g x| ≤ u + 2*r/u

def caDerivativePairsStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ m n : ℕ, 0 < n → n < m → ∀ x u : ℝ, 0 < u →
      |deriv (cavityN p P n) x - deriv (cavityN p P m) x| ≤ u + 2*caErr p C n/u

def caDCauchyStatement : Prop :=
  ∀ (D : ℕ → ℝ → ℝ) (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) →
    (∀ m n : ℕ, 0 < n → n < m → ∀ x u : ℝ, 0 < u →
      |D n x - D m x| ≤ u + 2*r n/u) → UniformCauchySeqOn D atTop univ

def caDUniformStatement : Prop :=
  ∀ D : ℕ → ℝ → ℝ, UniformCauchySeqOn D atTop univ →
    ∃ d : ℝ → ℝ, TendstoUniformly D d atTop

def caIdentifyStatement : Prop :=
  ∀ (f : ℕ → ℝ → ℝ) (g d : ℝ → ℝ),
    (∀ n, 0 < n → caRegular (f n)) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      TendstoUniformly (fun n => deriv (f n)) d atTop →
      Differentiable ℝ g ∧ deriv g = d

def caDClosedStatement : Prop :=
  ∀ (D : ℕ → ℝ → ℝ) (d : ℝ → ℝ), TendstoUniformly D d atTop →
    (∀ n, 0 < n → (∀ h, |D n h| ≤ 1) ∧ LipschitzWith 1 (D n)) →
      (∀ h, |d h| ≤ 1) ∧ LipschitzWith 1 d

def caSmoothStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    caRegular (cavityI p P)

end Parisi
