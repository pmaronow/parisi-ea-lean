-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.ParameterWitnesses
public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.GridData
public import Parisi.Vendor.Spin.SpinGlassOrder.GaussianCalculus
public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup
public import Parisi.Vendor.Scalar.SKMB.Paper.DoobKernel
public import Parisi.Vendor.Scalar.SKMB.ParisiFormula.GaussianCosh

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.WIT

open MeasureTheory Set

noncomputable section

def terminal (x : ℝ) : ℝ := Real.log (2 * Real.cosh x)

def diracTrial (t γ q : ℝ) : ℝ :=
  scalarGaussianHeat terminal (γ + t * q) 0 + t * (1 - q) ^ 2 / 4

def rightTrial (t γ q r θ : ℝ) : ℝ :=
  scalarGaussianHeat (scalarGaussianTilt (1 - θ) (Real.toNNReal (t * (r - q))) terminal)
      (γ + t * q) 0 +
    t * (1 - r) / 2 - t / 4 * (1 - ((1 - θ) * q ^ 2 + θ * r ^ 2))

def tanhSquareAverage (v : ℝ) : ℝ :=
  scalarGaussianHeat (fun x => Real.tanh x ^ 2) v 0

def coshWeight (a x : ℝ) : ℝ := Real.exp (a * x) / (2 * Real.cosh x)

def averagedDoob (v d : ℝ) (f : ℝ → ℝ) : ℝ :=
  scalarGaussianHeat (Paper.doobOperator (Real.toNNReal d) f) v 0

def rightTiltResponse (v d : ℝ) : ℝ :=
  averagedDoob v d terminal - scalarGaussianHeat terminal v 0 - d / 2

def rightSecondMoment (v d : ℝ) : ℝ :=
  averagedDoob v d (fun x => Real.tanh x ^ 2)

def DiracMixtureGridData : Prop :=
  ∀ (q r : Icc (0 : ℝ) 1),
    GRID0.mix (orderDirac q) (orderDirac r) 0 = orderDirac q ∧
    ∀ θ ∈ Icc (0 : ℝ) 1,
      (∀ x : ℝ, cumulative (GRID0.mix (orderDirac q) (orderDirac r) θ) x =
        (1 - θ) * (if (q : ℝ) ≤ x then 1 else 0) + θ * (if (r : ℝ) ≤ x then 1 else 0)) ∧
      overlapMoment (GRID0.mix (orderDirac q) (orderDirac r) θ) 2 =
        (1 - θ) * (q : ℝ) ^ 2 + θ * (r : ℝ) ^ 2 ∧
      ∀ levels : List ℝ, GRID0.IsGrid levels → (q : ℝ) ∈ levels → (r : ℝ) ∈ levels →
        IsTrialGrid (GRID0.mix (orderDirac q) (orderDirac r) θ) levels

def RightTrialEvaluation : Prop :=
  DiracMixtureGridData → ∀ (t γ : ℝ), 0 ≤ t → 0 ≤ γ →
    ∀ (Φ : OrderParameter → ℝ), IsParisiFunctional t γ Φ →
    ∀ (q r : Icc (0 : ℝ) 1), (q : ℝ) ≤ (r : ℝ) → ∀ θ ∈ Icc (0 : ℝ) 1,
      Φ (GRID0.mix (orderDirac q) (orderDirac r) θ) = rightTrial t γ q r θ

def DiracTrialDerivative : Prop :=
  ∀ (t γ : ℝ), 0 < t → 0 < γ → ∀ q ∈ Icc (0 : ℝ) 1,
    HasDerivAt (diracTrial t γ) (t / 2 * (q - tanhSquareAverage (γ + t * q))) q

def TanhSquareAverageBounds : Prop :=
  ∀ v : ℝ, 0 < v → 0 < tanhSquareAverage v ∧ tanhSquareAverage v < 1

def TiltOneMassDerivative : Prop :=
  ∀ d : ℝ, 0 < d → ∀ x : ℝ,
    HasDerivAt (fun m => scalarGaussianTilt m (Real.toNNReal d) terminal x)
      (Paper.doobOperator (Real.toNNReal d) terminal x - terminal x - d / 2) 1

def RightTrialMassDerivative : Prop :=
  TiltOneMassDerivative → ∀ (t γ : ℝ), 0 < t → 0 ≤ γ →
    ∀ (q r : Icc (0 : ℝ) 1), (q : ℝ) < (r : ℝ) →
      HasDerivWithinAt (rightTrial t γ q r)
        (t / 4 * ((r : ℝ) ^ 2 - (q : ℝ) ^ 2) -
          rightTiltResponse (γ + t * (q : ℝ)) (t * ((r : ℝ) - (q : ℝ)))) (Icc 0 1) 0

def CoshHeatShifts : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f → SKMB.SpinGlass.HasLinearGrowth f →
    ∀ (d x : ℝ), 0 ≤ d →
      Paper.doobOperator (Real.toNNReal d) f x =
        coshWeight 1 x * scalarGaussianHeat f d (x + d) +
          coshWeight (-1) x * scalarGaussianHeat f d (x - d) ∧
      Paper.doobOperator (Real.toNNReal d) (fun y => Real.tanh y * f y) x =
        coshWeight 1 x * scalarGaussianHeat f d (x + d) -
          coshWeight (-1) x * scalarGaussianHeat f d (x - d)

def DriftedHeatDerivative : Prop :=
  ∀ (f f₁ f₂ : ℝ → ℝ) (C₁ C₂ : ℝ),
    (∀ x : ℝ, HasDerivAt f (f₁ x) x) → (∀ x : ℝ, HasDerivAt f₁ (f₂ x) x) →
    Continuous f₂ → (∀ x : ℝ, |f₁ x| ≤ C₁) → (∀ x : ℝ, |f₂ x| ≤ C₂) →
    ∀ (a x d : ℝ), 0 ≤ d →
      HasDerivWithinAt (fun u => scalarGaussianHeat f u (x + a * u))
        (scalarGaussianHeat (fun y => f₂ y / 2 + a * f₁ y) d (x + a * d)) (Ici 0) d

def AveragedDoobHeatDerivative : Prop :=
  CoshHeatShifts → DriftedHeatDerivative →
    ∀ (f f₁ f₂ : ℝ → ℝ) (C₁ C₂ : ℝ),
      (∀ x : ℝ, HasDerivAt f (f₁ x) x) → (∀ x : ℝ, HasDerivAt f₁ (f₂ x) x) →
      Continuous f₂ → (∀ x : ℝ, |f₁ x| ≤ C₁) → (∀ x : ℝ, |f₂ x| ≤ C₂) →
      ∀ (v d : ℝ), 0 ≤ v → 0 ≤ d →
        Integrable (fun z => Paper.doobOperator (Real.toNNReal d) f (Real.sqrt v * z))
          standardNormal ∧
        HasDerivWithinAt (fun u => averagedDoob v u f)
          (averagedDoob v d (fun y => f₂ y / 2 + Real.tanh y * f₁ y)) (Ici 0) d

def RightCellDerivatives : Prop :=
  CoshHeatShifts → DriftedHeatDerivative → AveragedDoobHeatDerivative →
    ∀ v : ℝ, 0 ≤ v →
      (∀ d : ℝ, 0 ≤ d → HasDerivWithinAt (rightTiltResponse v)
        (rightSecondMoment v d / 2) (Ici 0) d) ∧
      HasDerivWithinAt (rightSecondMoment v)
        (scalarGaussianHeat (fun x => (Real.cosh x)⁻¹ ^ 4) v 0) (Ici 0) 0

def GaussianSmallWindow : Prop :=
  ∀ R : ℝ, 0 < R → R ≤ 1 →
    2 * R * (Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) ≤
      standardNormal.real (Icc (-R) R)

def StabilityIntegralOnWindow : Prop :=
  ∀ (t γ : ℝ), 0 ≤ t → 0 ≤ γ → 0 < γ + t → ∀ q : Icc (0 : ℝ) 1,
    (Real.cosh (1 : ℝ))⁻¹ ^ 4 *
      standardNormal.real (Icc (-(1 / Real.sqrt (γ + t))) (1 / Real.sqrt (γ + t))) ≤
        pointMassStabilityIntegral t γ q

def Target : Prop :=
  (∀ t : ℝ, 0 < t → ∃ U : OrderParameter → ℝ → ℝ, ScalarGridResults t U) →
  Internal.FixedFieldParisiStrict →
    (∃ (P : ℝ → ℝ → ℝ) (μ : ℝ → ℝ → OrderParameter), IsParisiPressure P μ) ∧
    ∀ (P : ℝ → ℝ → ℝ) (μ : ℝ → ℝ → OrderParameter), IsParisiPressure P μ →
      (∃ t : ℝ, 0 < t ∧ 0 < overlapMoment (μ t 0) 2) ∧
      (∃ (t γ : ℝ), 0 < t ∧ 0 < γ ∧
        0 < overlapMoment (μ t γ) 2 - overlapMoment (μ t γ) 1 ^ 2)

end
end SpinGlass.BP.WIT
