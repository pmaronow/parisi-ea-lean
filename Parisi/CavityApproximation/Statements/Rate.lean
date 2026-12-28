module
public import Parisi.CavityApproximation.Statements.Square

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caErr (p : Parameters) (C : ℝ) (n : ℕ) : ℝ :=
  4 * Real.exp (2 * p.t * C) / Real.sqrt n

def caLogDistStatement : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    |Real.log x - Real.log y| ≤ |x-y| * (x⁻¹ + y⁻¹)

def caYoungStatement : Prop :=
  caLogDistStatement → ∀ (n : ℝ), 0 ≤ n → ∀ x y : ℝ, 0 < x → 0 < y →
    Real.sqrt n * |Real.log x - Real.log y| ≤
      n * (x-y)^2 + ((x⁻¹)^2 + (y⁻¹)^2) / 2

def caWeightedStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) (K n : ℝ),
    0 < n → caSq μ (fun y => f y - g y) (K/n) →
    caSq μ (fun y => (f y)⁻¹) K → caSq μ (fun y => (g y)⁻¹) K →
    let b := fun y => n * (f y - g y)^2 + (((f y)⁻¹)^2 + ((g y)⁻¹)^2) / 2
    Integrable b μ ∧ (∫ y, b y ∂μ) ≤ 2*K

def caLogRateStatement : Prop :=
  caLogIntStatement → caYoungStatement → caLogDistStatement → caWeightedStatement →
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (f g : X → ℝ) (K n : ℝ), 0 < n → caBoth μ f K → caBoth μ g K →
      caSq μ (fun y => f y - g y) (K/n) →
      |(∫ y, Real.log (f y) ∂μ) - (∫ y, Real.log (g y) ∂μ)| ≤ 2*K / Real.sqrt n

def caPrefixValueStatement : Prop :=
  caValuesStatement → caPrefixStatement →
    ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
      ∀ (m n : ℕ), 0 < n → ∀ hnm : n ≤ m, ∀ h,
      cavityN p P n h = terminal h + ∫ y, Real.log (caHead hnm h y) ∂caMix p P m

def caScaleStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ) (n : ℕ) (t x y : ℝ),
    |x-y| ≤ 2 * caK (p.t*C) / Real.sqrt n → |(t+x) - (t+y)| ≤ caErr p C n

def caPairRateStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ (m n : ℕ), 0 < n → n < m → ∀ h, |cavityN p P n h - cavityN p P m h| ≤ caErr p C n

def caDecayStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), Tendsto (caErr p C) atTop (𝓝 0)

def caCompleteStatement : Prop :=
  ∀ f r : ℕ → ℝ, Tendsto r atTop (𝓝 0) →
    (∀ m n : ℕ, 0 < n → n < m → |f n - f m| ≤ r n) →
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    ∀ n : ℕ, 0 < n → |f n - limUnder atTop f| ≤ r n

def caRateStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    (∀ h, Tendsto (fun n => cavityN p P n h) atTop (𝓝 (cavityI p P h))) ∧
    (∀ (n : ℕ), 0 < n → ∀ h, |cavityN p P n h - cavityI p P h| ≤ caErr p C n)

end Parisi
