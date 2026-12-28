module
public import Parisi.Model.Public
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup

@[expose] public section
open MeasureTheory Set
namespace Parisi.ScalarSmoothing

def GrowthStatement : Prop :=
  ∀ (f : ℝ → ℝ), LipschitzWith 1 f → ∀ (s : ℝ), 0 ≤ s → ∀ h z : ℝ,
    |f (h + Real.sqrt s * z)| ≤ |f 0| + |h| + Real.sqrt s * |z|

def MeanIntegrableStatement : Prop :=
  ∀ (s : ℝ), 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ h : ℝ,
    Integrable (fun z => f (h + Real.sqrt s * z)) standard

def MomentIntegrableStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ h : ℝ,
    Integrable (fun z => Real.exp (θ * f (h + Real.sqrt s * z))) standard

def PositiveStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ h : ℝ,
    0 < ∫ z, Real.exp (θ * f (h + Real.sqrt s * z)) ∂standard

def BranchStatement : Prop :=
  ∀ (θ : ℝ), 0 ≤ θ → ∀ a b : ℝ,
    (if θ = 0 then a else b / θ) = (if 0 < θ then θ⁻¹ * b else a)

def UnitLipStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f →
    LipschitzWith 1 (smooth θ s f)

def LipAdapterStatement : Prop :=
  BranchStatement → UnitLipStatement

def KernelStatement : Prop :=
  GrowthStatement ∧ MeanIntegrableStatement ∧ MomentIntegrableStatement ∧
    PositiveStatement ∧ UnitLipStatement

def TiltAgreementStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f →
    smooth θ s f = SpinGlass.scalarGaussianTilt θ s.toNNReal f

def TiltAdapterStatement : Prop :=
  BranchStatement → TiltAgreementStatement

def TranslationStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f →
    ∀ c h : ℝ, smooth θ s (fun x => f x + c) h = smooth θ s f h + c

def TranslationAdapterStatement : Prop :=
  TiltAgreementStatement → TranslationStatement

def SemigroupStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s → ∀ f : ℝ → ℝ, LipschitzWith 1 f →
    ∀ v : ℝ, 0 ≤ v → smooth θ s (smooth θ v f) = smooth θ (s + v) f

def SemigroupAdapterStatement : Prop :=
  TiltAgreementStatement → UnitLipStatement → SemigroupStatement

def MilestoneStatement : Prop :=
  TranslationStatement ∧ SemigroupStatement

def ZeroVarianceStatement : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℝ, LipschitzWith 1 f → smooth θ 0 f = f

def ZeroAdapterStatement : Prop :=
  TiltAgreementStatement → ZeroVarianceStatement

end Parisi.ScalarSmoothing
