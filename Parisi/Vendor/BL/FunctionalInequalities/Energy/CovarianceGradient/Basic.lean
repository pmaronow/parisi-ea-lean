-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Euclidean.LipschitzApproximation.Measurable
public import Parisi.Vendor.BL.FunctionalInequalities.Energy.Relaxation.Basic
public import Parisi.Vendor.BL.FunctionalInequalities.Probability.Support.Affine
public import Parisi.Vendor.BL.FunctionalInequalities.Probability.Covariance.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace FunctionalInequalities.Energy

open Energy.Euclidean

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]

namespace CovarianceGradient

def density (ν : ProbabilityMeasure V) (g : V → ℝ) (x : V) : ℝ :=
  inner ℝ (Covariance.operator (ν : Measure V) (gradient g x)) (gradient g x)

theorem density_nonneg (ν : ProbabilityMeasure V) (g : V → ℝ) (x : V) :
    0 ≤ density ν g x := by
  unfold density
  rw [Covariance.operator_inner]
  exact covarianceBilin_self_nonneg _

structure Test (ν : ProbabilityMeasure V) where

  toFun : V → ℝ

  lipschitz : ∃ K : NNReal, LipschitzWith K toFun

  memLp_two : MemLp toFun 2 (ν : Measure V)

  integrable : Integrable (density ν toFun) (ν : Measure V)

end CovarianceGradient

namespace CovarianceGradient.Test

variable {ν : ProbabilityMeasure V}

instance : CoeFun (Test ν) (fun _ ↦ V → ℝ) :=
  ⟨toFun⟩

theorem continuous (f : Test ν) : Continuous f.toFun := by
  obtain ⟨K, hK⟩ := f.lipschitz
  exact hK.continuous

theorem integral_nonneg (f : Test ν) :
    0 ≤ ∫ x, Energy.CovarianceGradient.density ν f.toFun x ∂(ν : Measure V) :=
  MeasureTheory.integral_nonneg (Energy.CovarianceGradient.density_nonneg ν f.toFun)

def energy (f : Test ν) : NNReal :=
  ⟨∫ x, Energy.CovarianceGradient.density ν f.toFun x ∂(ν : Measure V), f.integral_nonneg⟩

@[simp, norm_cast]
theorem coe_energy (f : Test ν) :
    (f.energy : ℝ) = ∫ x, Energy.CovarianceGradient.density ν f.toFun x ∂(ν : Measure V) :=
  rfl

def toL2 (f : Test ν) : Lp ℝ 2 (ν : Measure V) :=
  f.memLp_two.toLp f.toFun

theorem toL2_coeFn (f : Test ν) :
    f.toL2 =ᵐ[(ν : Measure V)] f.toFun :=
  f.memLp_two.coeFn_toLp

theorem toL2_eq_toL2_iff (f g : Test ν) :
    f.toL2 = g.toL2 ↔ f.toFun =ᵐ[(ν : Measure V)] g.toFun :=
  MemLp.toLp_eq_toLp_iff f.memLp_two g.memLp_two

end CovarianceGradient.Test

namespace CovarianceGradient

def preEnergy (ν : ProbabilityMeasure V) : PreEnergy (Lp ℝ 2 (ν : Measure V)) where
  Test := Test ν
  toAmbient := Test.toL2
  energy := Test.energy

@[simp]
theorem preEnergy_toAmbient (ν : ProbabilityMeasure V) (f : Test ν) :
    (preEnergy ν).toAmbient f = f.toL2 :=
  rfl

@[simp]
theorem preEnergy_energy (ν : ProbabilityMeasure V) (f : Test ν) :
    (preEnergy ν).energy f = f.energy :=
  rfl

def relaxation (ν : ProbabilityMeasure V) : Functional (Lp ℝ 2 (ν : Measure V)) :=
  (preEnergy ν).sequentialRelaxation

theorem relaxation_apply (ν : ProbabilityMeasure V) (f : Lp ℝ 2 (ν : Measure V)) :
    relaxation ν f = (preEnergy ν).sequentialRelaxation f :=
  rfl

end CovarianceGradient

section Representative

variable [SecondCountableTopology V]

namespace Euclidean

omit [InnerProductSpace ℝ V] [CompleteSpace V] [BorelSpace V] [SecondCountableTopology V] in

theorem eqOn_support_of_ae_eq {ν : Measure V} {g₁ g₂ : V → ℝ}
    (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h : g₁ =ᵐ[ν] g₂) :
    Set.EqOn g₁ g₂ ν.support := by
  have hopen : IsOpen {x | g₁ x ≠ g₂ x} := isOpen_ne_fun h₁ h₂
  have hnull : ν {x | g₁ x ≠ g₂ x} = 0 := h
  intro x hx
  by_contra hne
  exact Measure.subset_compl_support_of_isOpen hopen hnull hne hx

omit [BorelSpace V] in

theorem gradient_ae_eq_of_ae_eq {ν : Measure V} (hfr : ν (frontier ν.support) = 0)
    {g₁ g₂ : V → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h : g₁ =ᵐ[ν] g₂) :
    gradient g₁ =ᵐ[ν] gradient g₂ := by
  have heq := eqOn_support_of_ae_eq h₁ h₂ h
  have hsupp : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  have hfr' : ∀ᵐ x ∂ν, x ∉ frontier ν.support := compl_mem_ae_iff.mpr hfr
  filter_upwards [hsupp, hfr'] with x hx hxf
  have hint : x ∈ interior ν.support := by
    rw [Measure.isClosed_support.frontier_eq] at hxf
    exact by_contra fun hnot ↦ hxf ⟨hx, hnot⟩
  have hgerm : g₁ =ᶠ[𝓝 x] g₂ := by
    filter_upwards [isOpen_interior.mem_nhds hint] with y hy
    exact heq (interior_subset hy)
  simp only [gradient, hgerm.fderiv_eq]

end Euclidean

namespace CovarianceGradient

theorem density_ae_eq_of_ae_eq (ν : ProbabilityMeasure V)
    (hfr : (ν : Measure V) (frontier (ν : Measure V).support) = 0)
    {g₁ g₂ : V → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂) (h : g₁ =ᵐ[(ν : Measure V)] g₂) :
    density ν g₁ =ᵐ[(ν : Measure V)] density ν g₂ := by
  filter_upwards [gradient_ae_eq_of_ae_eq hfr h₁ h₂ h] with x hx
  simp only [density, hx]

end CovarianceGradient

namespace CovarianceGradient.Test

theorem energy_eq_of_toL2_eq {ν : ProbabilityMeasure V}
    (hfr : (ν : Measure V) (frontier (ν : Measure V).support) = 0)
    {f g : Test ν} (hfg : f.toL2 = g.toL2) :
    f.energy = g.energy := by
  apply NNReal.eq
  simp only [coe_energy]
  exact integral_congr_ae (density_ae_eq_of_ae_eq ν hfr f.continuous
    g.continuous ((toL2_eq_toL2_iff f g).mp hfg))

end CovarianceGradient.Test

end Representative

section Rademacher

variable [FiniteDimensional ℝ V]

namespace CovarianceGradient.Test

theorem ae_hasGradientAt {ν : ProbabilityMeasure V}
    (f : Test ν) (m : Measure V) [m.IsAddHaarMeasure]
    (hac : (ν : Measure V) ≪ m) :
    ∀ᵐ x ∂(ν : Measure V), HasGradientAt f.toFun (gradient f.toFun x) x := by
  obtain ⟨K, hK⟩ := f.lipschitz
  filter_upwards [hac.ae_le
    (LipschitzApproximation.ae_differentiableAt_of_locallyLipschitz hK.locallyLipschitz m)]
    with x hx
  exact hx.hasGradientAt

end CovarianceGradient.Test

end Rademacher

end FunctionalInequalities.Energy

namespace FunctionalInequalities.Energy.CovarianceGradient.Intrinsic

open Energy.Euclidean

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [FiniteDimensional ℝ E]

def preEnergy (μ : ProbabilityMeasure E) :
    PreEnergy
      (Lp ℝ 2
        (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction)) :=
  Energy.CovarianceGradient.preEnergy (Probability.intrinsicMeasure μ)

def energy (μ : ProbabilityMeasure E) :
    Functional
      (Lp ℝ 2
        (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction)) :=
  (preEnergy μ).sequentialRelaxation

omit [CompleteSpace E] in

@[simp]
theorem preEnergy_eq_intrinsicMeasure (μ : ProbabilityMeasure E) :
    preEnergy μ = Energy.CovarianceGradient.preEnergy (Probability.intrinsicMeasure μ) :=
  rfl

section IntrinsicEnergy

omit [CompleteSpace E]

theorem energy_eq_relaxation_intrinsicMeasure (μ : ProbabilityMeasure E) :
    energy μ = Energy.CovarianceGradient.relaxation (Probability.intrinsicMeasure μ) :=
  rfl

theorem energy_apply (μ : ProbabilityMeasure E)
    (f :
      Lp ℝ 2
        (Probability.intrinsicMeasure μ : Measure (Probability.affineSupport μ).direction)) :
    energy μ f =
      (Energy.CovarianceGradient.preEnergy
            (Probability.intrinsicMeasure μ)).sequentialRelaxation
        f :=
  rfl

end IntrinsicEnergy

end FunctionalInequalities.Energy.CovarianceGradient.Intrinsic
