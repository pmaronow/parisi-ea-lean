module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Parisi

def sRIntegrand (m : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ((1-θ)^(2*m-1) / (2*m-1).factorial) * iteratedDerivWithin (2*m) f (Icc 0 1) θ

def SRTaylorIntegralStatement : Prop :=
  ∀ (m : ℕ) (f : ℝ → ℝ), 4 ≤ m → ContDiffOn ℝ (2*m : ℕ) f (Icc 0 1) →
    IntervalIntegrable (sRIntegrand m f) volume 0 1 ∧
    f 1 - (∑ j ∈ Finset.range (2*m), iteratedDerivWithin j f (Icc 0 1) 0 / j.factorial) =
      ∫ θ in (0:ℝ)..1, sRIntegrand m f θ

def SRTaylorKernelStatement : Prop :=
  ∀ (m : ℕ) (f : ℝ → ℝ) (M : ℝ),
    IntervalIntegrable (sRIntegrand m f) volume 0 1 →
    (∀ θ ∈ Icc (0:ℝ) 1, |iteratedDerivWithin (2*m) f (Icc 0 1) θ| ≤ M) →
    |∫ θ in (0:ℝ)..1, sRIntegrand m f θ| ≤ M

def SRWeightedTaylorStatement : Prop :=
  ∀ (X : Type) [Fintype X] (m : ℕ) (c : X → ℝ) (g : X → ℝ → ℝ) (f : ℝ → ℝ),
    (∀ θ, f θ = ∑ z, g z θ * c z) →
    (∀ z, ∀ j : ℕ, ContDiffOn ℝ j (g z) (Icc 0 1)) →
    f 1 - (∑ j ∈ Finset.range (2*m), iteratedDerivWithin j f (Icc 0 1) 0 / j.factorial) =
      ∑ z, (g z 1 - ∑ j ∈ Finset.range (2*m),
        iteratedDerivWithin j (g z) (Icc 0 1) 0 / j.factorial) * c z

def SRTaylorBoundStatement : Prop :=
  ∀ (m : ℕ) (f : ℝ → ℝ) (M : ℝ), 4 ≤ m → ContDiffOn ℝ (2*m : ℕ) f (Icc 0 1) →
    (∀ θ ∈ Icc (0:ℝ) 1, |iteratedDerivWithin (2*m) f (Icc 0 1) θ| ≤ M) →
    |f 1 - (∑ j ∈ Finset.range (2*m), iteratedDerivWithin j f (Icc 0 1) 0 / j.factorial)| ≤ M

end Parisi
