module
public import Parisi.CavityApproximation.Statements.Rate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Cascade Contracts

def caPlus {n : ℕ} (y : CaVec n) : ℝ := caAvg fun i => Real.exp (y i)
def caMinus {n : ℕ} (y : CaVec n) : ℝ := caAvg fun i => Real.exp (-y i)

def caTilt (a b h : ℝ) : ℝ := Real.log (a * Real.exp h + b * Real.exp (-h))

def caSlope (a b h : ℝ) : ℝ :=
  (a * Real.exp h - b * Real.exp (-h)) / (a * Real.exp h + b * Real.exp (-h))

def caD {n : ℕ} (h : ℝ) (y : CaVec n) : ℝ := caSlope (caPlus y) (caMinus y) h
def caD2 {n : ℕ} (h : ℝ) (y : CaVec n) : ℝ := 1 - caD h y ^ 2

def caRegular (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ (∀ h, |deriv f h| ≤ 1) ∧ LipschitzWith 1 (deriv f)

def caTwoTermsStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : CaVec n, 0 < caPlus y ∧ 0 < caMinus y ∧
    (fun h => caF h y) = caTilt (caPlus y) (caMinus y)

def caScalarDerivStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ h,
    HasDerivAt (caTilt a b) (caSlope a b h) h ∧
    HasDerivAt (caSlope a b) (1 - caSlope a b h ^ 2) h

def caScalarBoundsStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ h, |caSlope a b h| ≤ 1 ∧
    0 ≤ 1 - caSlope a b h ^ 2 ∧ |1 - caSlope a b h ^ 2| ≤ 1

def caDMeasStatement : Prop :=
  ∀ (n : ℕ) (h : ℝ), Measurable (caD (n := n) h) ∧ Measurable (caD2 (n := n) h)

def caPathStatement : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (h : ℝ) (y : CaVec n),
    HasDerivAt (fun x => caF x y) (caD h y) h ∧ HasDerivAt (fun x => caD x y) (caD2 h y) h ∧
    |caD h y| ≤ 1 ∧ 0 ≤ caD2 h y ∧ |caD2 h y| ≤ 1

def caUnderStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (F D : ℝ → X → ℝ), (∀ h, Integrable (F h) μ) → (∀ h, Measurable (D h)) →
      (∀ h y, |D h y| ≤ 1) → (∀ h y, HasDerivAt (fun x => F x y) (D h y) h) →
      ∀ h, Integrable (D h) μ ∧ HasDerivAt (fun x => ∫ y, F x y ∂μ) (∫ y, D h y ∂μ) h ∧
        |∫ y, D h y ∂μ| ≤ 1

def caIntegratedStatement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (μ : Measure (CaVec n)) [IsProbabilityMeasure μ],
    (∀ h, Integrable (caF h) μ) → ∀ h,
    HasDerivAt (fun x => ∫ y, caF x y ∂μ) (∫ y, caD h y ∂μ) h ∧
    HasDerivAt (fun x => ∫ y, caD x y ∂μ) (∫ y, caD2 h y ∂μ) h ∧
    |∫ y, caD h y ∂μ| ≤ 1 ∧ 0 ≤ (∫ y, caD2 h y ∂μ) ∧ |∫ y, caD2 h y ∂μ| ≤ 1

def caDerivativeLipStatement : Prop :=
  ∀ f g k : ℝ → ℝ, (∀ h, HasDerivAt f (g h) h ∧ HasDerivAt g (k h) h ∧
    |g h| ≤ 1 ∧ 0 ≤ k h ∧ |k h| ≤ 1) →
      caRegular f ∧ ∀ h, 0 ≤ deriv (deriv f) h ∧ deriv (deriv f) h ≤ 1

def caFiniteSmoothStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    ∀ n : ℕ, 0 < n → caRegular (cavityN p P n) ∧
      ∀ h, 0 ≤ deriv (deriv (cavityN p P n)) h ∧ deriv (deriv (cavityN p P n)) h ≤ 1

end Parisi
