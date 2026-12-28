-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Relaxation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace FunctionalInequalities.Energy.SmoothGradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

structure Test (μ : ProbabilityMeasure E) where

  toFun : E → ℝ

  contDiff : ContDiff ℝ ∞ toFun

  memLp_two : MemLp toFun 2 (μ : Measure E)

  gradient_sq_integrable :
    Integrable (fun x ↦ ‖gradient toFun x‖ ^ 2) (μ : Measure E)

namespace Test

variable {μ : ProbabilityMeasure E}

instance : CoeFun (Test μ) (fun _ ↦ E → ℝ) :=
  ⟨toFun⟩

theorem gradientSq_nonneg (f : Test μ) (x : E) :
    0 ≤ ‖gradient f.toFun x‖ ^ 2 :=
  sq_nonneg _

theorem gradientIntegral_nonneg (f : Test μ) :
    0 ≤ ∫ x, ‖gradient f.toFun x‖ ^ 2 ∂(μ : Measure E) :=
  integral_nonneg f.gradientSq_nonneg

def energy (f : Test μ) : NNReal :=
  ⟨∫ x, ‖gradient f.toFun x‖ ^ 2 ∂(μ : Measure E), f.gradientIntegral_nonneg⟩

@[simp, norm_cast]
theorem coe_energy (f : Test μ) :
    (f.energy : ℝ) = ∫ x, ‖gradient f.toFun x‖ ^ 2 ∂(μ : Measure E) :=
  rfl

def toL2 (f : Test μ) : Lp ℝ 2 (μ : Measure E) :=
  f.memLp_two.toLp f.toFun

theorem toL2_coeFn (f : Test μ) :
    f.toL2 =ᵐ[(μ : Measure E)] f.toFun :=
  f.memLp_two.coeFn_toLp

end Test

def preEnergy (μ : ProbabilityMeasure E) [FiniteDimensional ℝ E]
    [BorelSpace E] [SecondCountableTopology E] :
    PreEnergy (Lp ℝ 2 (μ : Measure E)) where
  Test := Test μ
  toAmbient := Test.toL2
  energy := Test.energy

@[simp]
theorem preEnergy_toAmbient (μ : ProbabilityMeasure E) [FiniteDimensional ℝ E]
    [BorelSpace E] [SecondCountableTopology E]
    (f : Test μ) :
    (preEnergy μ).toAmbient f = f.toL2 :=
  rfl

@[simp]
theorem preEnergy_energy (μ : ProbabilityMeasure E) [FiniteDimensional ℝ E]
    [BorelSpace E] [SecondCountableTopology E]
    (f : Test μ) :
    (preEnergy μ).energy f = f.energy :=
  rfl

def relaxation (μ : ProbabilityMeasure E) [FiniteDimensional ℝ E]
    [BorelSpace E] [SecondCountableTopology E] :
    Functional (Lp ℝ 2 (μ : Measure E)) :=
  (preEnergy μ).sequentialRelaxation

theorem relaxation_apply (μ : ProbabilityMeasure E) [FiniteDimensional ℝ E]
    [BorelSpace E] [SecondCountableTopology E]
    (f : Lp ℝ 2 (μ : Measure E)) :
    relaxation μ f =
      (preEnergy μ).sequentialRelaxation f :=
  rfl

end FunctionalInequalities.Energy.SmoothGradient
