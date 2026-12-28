-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.ScalarGaussianSemigroup
public import Parisi.Vendor.Scalar.SKMB.Common.Mathlib.Probability.Distributions.Gaussian.ColeHopf
public import Parisi.Vendor.Scalar.SKMB.Paper.JTVariational
public import Parisi.Vendor.Scalar.SKMB.Paper.ParisiSolution

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.ADAPT

open MeasureTheory
open scoped NNReal

def PotentialWeakContinuity : Prop :=
  ∀ (β x : ℝ), Continuous (fun η : SpinGlass.OrderParameter =>
    Paper.parisiPotential β (η : Paper.ParisiMeasure) (0, x))

def TrialGridFiniteSupport : Prop :=
  ∀ (η : SpinGlass.OrderParameter) (levels : List ℝ),
    SpinGlass.IsTrialGrid η levels →
    ((η : Paper.ParisiMeasure) : Measure Paper.Overlap).support.Finite

def TrialGridCellCDF : Prop :=
  ∀ (η : SpinGlass.OrderParameter) (earlier : List ℝ) (q r : ℝ) (tail : List ℝ),
    SpinGlass.IsTrialGrid η (earlier ++ q :: r :: tail) →
    ∀ s ∈ Set.Ico q r,
      Paper.parisiCDF (η : Paper.ParisiMeasure) s = SpinGlass.cumulative η q

def ShiftedColeHopfStep : Prop :=
  ∀ (a : ℝ) (v : ℝ≥0) (f : ℝ → ℝ),
    0 ≤ a → ColeHopfFoundation.ProbabilityTheory.HasLinearGrowth f → Measurable f → ∀ (x : ℝ),
      SpinGlass.scalarGaussianTilt a v (fun y => Real.log 2 + f y) x =
        Real.log 2 + ColeHopfFoundation.ProbabilityTheory.coleHopf a v f x

def GridRecursionFromCells : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ (η : SpinGlass.OrderParameter) (levels : List ℝ) (V : ℝ → ℝ → ℝ),
    SpinGlass.IsTrialGrid η levels →
    (∀ x : ℝ, V 1 x = Real.log (2 * Real.cosh x)) →
    (∀ (earlier : List ℝ) (q r : ℝ) (tail : List ℝ),
      earlier ++ q :: r :: tail = levels →
      0 ≤ q → q < r → r ≤ 1 →
      V q = SpinGlass.scalarGaussianTilt (SpinGlass.cumulative η q)
        (t * (r - q)).toNNReal (V r)) →
    V 0 = SpinGlass.gridValue t η levels

def DonorMidpoint : Prop :=
  ∀ (μ ν : SpinGlass.OrderParameter),
    (SpinGlass.parisiMidpoint μ ν : Paper.ParisiMeasure) =
      Paper.parisiMix (μ : Paper.ParisiMeasure) (ν : Paper.ParisiMeasure) (1 / 2)

end SpinGlass.BP.ADAPT
