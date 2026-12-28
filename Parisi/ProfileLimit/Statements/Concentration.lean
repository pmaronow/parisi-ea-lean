module
public import Parisi.Local.Profile

@[expose] public section
open MeasureTheory Filter Topology
namespace Parisi
open Local

def plimTraceLimitStatement : Prop :=
  ∀ (a m₁ m₂ δ b : ℕ → ℝ) (c C P I : ℝ), 0 ≤ c →
    Tendsto a atTop (𝓝 P) → Tendsto δ atTop (𝓝 0) → Tendsto b atTop (𝓝 0) →
    (∀ᶠ k in atTop, m₂ k ≤ m₁ k + C * Real.sqrt (δ k) + b k) →
    Tendsto (fun k => a k - c * (m₁ k - m₂ k)) atTop (𝓝 I) →
    I ≤ P

def plimFunctionalIntegrableStatement : Prop :=
  BorelSpace OrderLaw → ∀ (p : Parameters), Continuous (functional p) →
    ∀ Y : Law OrderLaw, Integrable (functional p) Y.toMeasure

def plimMinAeqStatement : Prop :=
  ∀ (p : Parameters) (Y : Law OrderLaw), Integrable (functional p) Y.toMeasure →
    Minimizes p (parisiMeasure p) →
    (∫ ν, functional p ν ∂Y.toMeasure) ≤ optimum p →
    ∀ᵐ ν ∂Y.toMeasure, functional p ν = optimum p

def plimIncrementStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    Tendsto (fun n => increment p (D n).K) atTop (𝓝 (optimum p))

def plimMixtureUpperStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
      Integrable (functional p) Y.toMeasure →
      (∫ ν, functional p ν ∂Y.toMeasure) ≤ optimum p

def plimConcentrationStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System), regular C D →
    ∀ Y : Law OrderLaw, convergesToMixture p C D Y →
      ∀ᵐ ν ∂Y.toMeasure, ν = parisiMeasure p

end Parisi
