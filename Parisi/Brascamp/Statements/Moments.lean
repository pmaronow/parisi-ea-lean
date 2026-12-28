module

public import Parisi.Local.Analysis
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace Parisi
open Local

def blTangentStatement : Prop :=
  ∀ (I : Type) [Fintype I] (U : (I → ℝ) → ℝ) (c : ℝ),
    ContDiff ℝ ∞ U → (∀ x, curvature c U x) → ∀ x,
    U 0 + fderiv ℝ U 0 x + c / 2 * sqNorm x ≤ U x

def blLinearStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (b : (I → ℝ) →L[ℝ] ℝ) (c : ℝ),
    0 < c → ∃ C : ℝ, ∀ x, -C ≤ b x + c / 4 * sqNorm x

def blQuadraticStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (U : (I → ℝ) → ℝ) (c : ℝ),
    0 < c → ContDiff ℝ ∞ U → (∀ x, curvature c U x) →
    ∃ C : ℝ, ∀ x, c / 4 * sqNorm x - C ≤ U x

def blGaussianStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : ℝ), 0 < a →
    Integrable (fun x : I → ℝ => sqNorm x * Real.exp (-a * sqNorm x)) volume

def blWeightStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)) (U : (I → ℝ) → ℝ) (a C : ℝ),
    Continuous U → densityOn P univ U → (∀ x, a * sqNorm x - C ≤ U x) →
    Integrable (fun x : I → ℝ => sqNorm x * Real.exp (-a * sqNorm x)) volume →
    Integrable sqNorm P.toMeasure

def blMomentStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ)) (c : ℝ),
    0 < c → strongLaw c P → Integrable sqNorm P.toMeasure

def blRaw (I : Type) [Fintype I] : EuclideanSpace ℝ I ≃L[ℝ] (I → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)

def blMetricStatement : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L →
    (lip L f ↔ LipschitzWith L.toNNReal (f ∘ blRaw I))

def blLipContinuousStatement : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L → lip L f → Continuous f

def blGrowthStatement : Prop :=
  ∀ (I : Type) [Fintype I] (P : Law (I → ℝ)) (L : ℝ) (f : (I → ℝ) → ℝ),
    Integrable sqNorm P.toMeasure → Continuous f → lip L f →
    Integrable (fun x => f x ^ 2) P.toMeasure

def blLipSquareStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (P : Law (I → ℝ)) (c : ℝ),
    0 < c → strongLaw c P → ∀ (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L → lip L f →
    Integrable (fun x => f x ^ 2) P.toMeasure

end Parisi
