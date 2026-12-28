module
public import Parisi.ScalarSmoothing.Statements.Kernel

@[expose] public section
open MeasureTheory Set
namespace Parisi.ScalarSmoothing

def StepIntegrable (θ s : ℝ) (f : ℝ → ℝ) (h : ℝ) : Prop :=
  Integrable (fun z => f (h + Real.sqrt s * z)) standard ∧
  Integrable (fun z => Real.exp (θ * f (h + Real.sqrt s * z))) standard

def LipIntegrableStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f →
    ∀ h, StepIntegrable θ s f h

def UpperComparisonStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ (f g : ℝ → ℝ) (h : ℝ),
    StepIntegrable θ s f h → StepIntegrable θ s g h →
    ∀ c : ℝ, (∀ x, f x ≤ g x + c) → smooth θ s f h ≤ smooth θ s g h + c

def OrderStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ (f g : ℝ → ℝ) (h : ℝ),
    StepIntegrable θ s f h → StepIntegrable θ s g h →
    (∀ x, f x ≤ g x) → smooth θ s f h ≤ smooth θ s g h

def ContractionStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ (f g : ℝ → ℝ) (h : ℝ),
    StepIntegrable θ s f h → StepIntegrable θ s g h →
    ∀ C : ℝ, 0 ≤ C → (∀ x, |f x - g x| ≤ C) → |smooth θ s f h - smooth θ s g h| ≤ C

end Parisi.ScalarSmoothing
