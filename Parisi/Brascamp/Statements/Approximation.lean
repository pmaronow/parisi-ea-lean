module

public import Parisi.Brascamp.Statements.Moments
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Euclidean.LipschitzApproximation.Kernel

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ContDiff
namespace Parisi
open Local FunctionalInequalities.Energy.Euclidean.LipschitzApproximation

def blMollify {I : Type} [Fintype I] (r : ℝ) (f : (I → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  mollify volume (r / 2) (f ∘ blRaw I) ∘ (blRaw I).symm

def blMollifySmoothStatement : Prop :=
  ∀ (I : Type) [Fintype I] (r : ℝ) (f : (I → ℝ) → ℝ), 0 < r → Continuous f →
    ContDiff ℝ ∞ (blMollify r f)

def blMollifyLipStatement : Prop :=
  ∀ (I : Type) [Fintype I] (r : ℝ) (f : (I → ℝ) → ℝ) (K : ℝ≥0), 0 < r →
    LipschitzWith K (f ∘ blRaw I) → LipschitzWith K (blMollify r f ∘ blRaw I)

def blMollifyErrorStatement : Prop :=
  ∀ (I : Type) [Fintype I] (r L : ℝ) (f : (I → ℝ) → ℝ), 0 < r → 0 ≤ L →
    LipschitzWith L.toNNReal (f ∘ blRaw I) → ∀ x, |blMollify r f x - f x| ≤ L * r

def blApproxStatement : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℝ) (f : (I → ℝ) → ℝ), 0 ≤ L → lip L f →
    ∀ r : ℝ, 0 < r → ∃ g : (I → ℝ) → ℝ,
      ContDiff ℝ ∞ g ∧ lip L g ∧ ∀ x, |g x - f x| ≤ L * r

end Parisi
