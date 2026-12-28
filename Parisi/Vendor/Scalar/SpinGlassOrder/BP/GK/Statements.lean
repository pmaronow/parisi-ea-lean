-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GK

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ContDiff ENNReal NNReal Topology

noncomputable section

abbrev Coefficients (V : Type) := (Bond V → ℝ) × (V → ℝ)

def fieldShift {V : Type} (ρ : ℝ) (x z : V → ℝ) : V → ℝ :=
  fun i ↦ x i + Real.sqrt ρ * z i

def heatTilt {V : Type} [Fintype V] (a ρ : ℝ) (F : (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  if 0 < a then a⁻¹ * Real.log (gridHeat ρ (fun y ↦ Real.exp (a * F y)) x)
  else gridHeat ρ F x

def weightedHeatLaw {V : Type} [Fintype V] (a ρ : ℝ) (x : V → ℝ)
    (curr : ℝ) (F : (V → ℝ) → ℝ) : Measure (V → ℝ) :=
  ((standardGaussianVector V).map (fieldShift ρ x)).withDensity
    (fun y ↦ ENNReal.ofReal (Real.exp (a * (F y - curr))))

def IsHeatTest {V : Type} [Fintype V] (f : (V → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    |f x| ≤ C * Real.exp (C * ‖x‖) ∧
    (∀ i, |GRID0.coordinatePartial f x i| ≤ C * Real.exp (C * ‖x‖)) ∧
    (∀ i j, |GRID0.fieldHessian f x i j| ≤ C * Real.exp (C * ‖x‖))

def ExponentialJetsOn {E V : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E)
    (f : E × (V → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (s ×ˢ univ) ∧
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s ×ˢ (univ : Set (V → ℝ)),
    ‖iteratedFDerivWithin ℝ n f (s ×ˢ univ) z‖ ≤ C * Real.exp (C * ‖z.2‖)

def BoundedPositiveDerivativesOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f s ∧
  ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ C

def HasGridHeatDerivative {V : Type} [Fintype V] (f : (V → ℝ) → ℝ)
    (x : V → ℝ) (ρ : ℝ) : Prop :=
  Integrable (fun z ↦ f (fieldShift ρ x z)) (standardGaussianVector V) ∧
  Integrable (fun z ↦ GRID0.fieldLaplacian f (fieldShift ρ x z)) (standardGaussianVector V) ∧
  HasDerivWithinAt (fun v ↦ gridHeat v f x)
    (gridHeat ρ (GRID0.fieldLaplacian f) x / 2) (Ici 0) ρ

section Heat

def GaussianExponentialMoment : Prop :=
  ∀ (V : Type) [Fintype V] (A : ℝ),
    Integrable (fun z : V → ℝ ↦ Real.exp (A * ‖z‖)) (standardGaussianVector V)

def GaussianTranslationConvolution : Prop :=
  ∀ (V : Type) [Fintype V] (ρ σ : ℝ), 0 ≤ ρ → 0 ≤ σ → ∀ x : V → ℝ,
    ((standardGaussianVector V).prod (standardGaussianVector V)).map
        (fun z : (V → ℝ) × (V → ℝ) ↦ fieldShift σ (fieldShift ρ x z.1) z.2) =
      (standardGaussianVector V).map (fieldShift (ρ + σ) x)

def HeatAmplitudeDerivative : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
  ∀ (x : V → ℝ) (s : ℝ),
    HasDerivAt (fun t ↦ ∫ z, f (fun i ↦ x i + t * z i) ∂standardGaussianVector V)
      (∑ i, ∫ z, z i * GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i
        ∂standardGaussianVector V) s

def HeatCoordinateIBP : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
  ∀ (x : V → ℝ) (s : ℝ) (i : V),
    (∫ z, z i * GRID0.coordinatePartial f (fun j ↦ x j + s * z j) i
      ∂standardGaussianVector V) =
    s * (∫ z, GRID0.fieldHessian f (fun j ↦ x j + s * z j) i i ∂standardGaussianVector V)

def HeatVarianceDerivative : Prop :=
  GaussianExponentialMoment → HeatAmplitudeDerivative → HeatCoordinateIBP →
  ∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
  ∀ (x : V → ℝ) (ρ : ℝ), 0 ≤ ρ → HasGridHeatDerivative f x ρ

end Heat

section Smoothness

def RelativeIntegralDerivative : Prop :=
  ∀ (Ω E F : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (μ : Measure Ω) (s : Set E), Convex ℝ s →
  ∀ (f : E → Ω → F) (df : E → Ω → E →L[ℝ] F) (B : Ω → ℝ),
    Integrable B μ →
    (∀ x ∈ s, Integrable (f x) μ ∧ Integrable (df x) μ) →
    (∀ x ∈ s, ∀ z, HasFDerivWithinAt (fun y ↦ f y z) (df x z) s x ∧ ‖df x z‖ ≤ B z) →
    ∀ x ∈ s, HasFDerivWithinAt (fun y ↦ ∫ z, f y z ∂μ) (∫ z, df x z ∂μ) s x

def RelativeTaylorIntegral : Prop :=
  RelativeIntegralDerivative →
  ∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (μ : Measure Ω) (s : Set E) (n : ℕ), Convex ℝ s →
  ∀ (f : E → Ω → ℝ) (P : E → Ω → FormalMultilinearSeries ℝ E ℝ) (B : ℕ → Ω → ℝ),
    (∀ z, HasFTaylorSeriesUpToOn n (fun y ↦ f y z) (fun y ↦ P y z) s) →
    (∀ k ≤ n, Integrable (B k) μ) →
    (∀ x ∈ s, ∀ k ≤ n, AEStronglyMeasurable (fun z ↦ P x z k) μ) →
    (∀ x ∈ s, ∀ k ≤ n, ∀ z, ‖P x z k‖ ≤ B k z) →
    HasFTaylorSeriesUpToOn n (fun x ↦ ∫ z, f x z ∂μ) (fun x k ↦ ∫ z, P x z k ∂μ) s

def ProductDerivative : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : Set E) (i j : ℝ) (F : ℝ × E → ℝ) (D : ℝ × E → E →L[ℝ] ℝ)
    (B : ℝ × E → ℝ),
    (∀ z ∈ Icc i j ×ˢ s, HasFDerivWithinAt (fun e ↦ F (z.1, e)) (D z) s z.2) →
    (∀ z ∈ Icc i j ×ˢ s, HasDerivWithinAt (fun t ↦ F (t, z.2)) (B z) (Icc i j) z.1) →
    ContinuousOn B (Icc i j ×ˢ s) →
    ∀ z ∈ Icc i j ×ˢ s, HasFDerivWithinAt F
      (((1 : ℝ →L[ℝ] ℝ).smulRight (B z)).coprod (D z)) (Icc i j ×ˢ s) z

def heatAverage {E V : Type} [Fintype V] (F : E × (V → ℝ) → ℝ) (z : ℝ × E) : ℝ :=
  gridHeat z.1 (fun w ↦ F (z.2, w)) 0

def heatParameterPartial {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (F : E × (V → ℝ) → ℝ) (v : E) (z : E × (V → ℝ)) : ℝ :=
  fderivWithin ℝ F (s ×ˢ univ) z (v, 0)

def heatFieldLaplacian {E V : Type} [Fintype V] (F : E × (V → ℝ) → ℝ)
    (z : E × (V → ℝ)) : ℝ :=
  GRID0.fieldLaplacian (fun w ↦ F (z.1, w)) z.2

def FieldJetClosure : Prop :=
  ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : Set E), Convex ℝ s → (interior s).Nonempty →
  ∀ (F : E × (V → ℝ) → ℝ), ExponentialJetsOn s F →
    (∀ v : E, ExponentialJetsOn s (heatParameterPartial s F v)) ∧
    ExponentialJetsOn s (heatFieldLaplacian F)

def HeatAverageSlices : Prop :=
  GaussianExponentialMoment → RelativeIntegralDerivative →
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
    ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) →
  ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty → 0 < R →
  ∀ (F : E × (V → ℝ) → ℝ), ExponentialJetsOn s F →
    ContinuousOn (heatAverage F) (Icc 0 R ×ˢ s) ∧
    (∃ C : ℝ, ∀ z ∈ Icc 0 R ×ˢ s, |heatAverage F z| ≤ C) ∧
    ∀ z ∈ Icc 0 R ×ˢ s,
      (∃ D : E →L[ℝ] ℝ, HasFDerivWithinAt (fun e ↦ heatAverage F (z.1, e)) D s z.2 ∧
        ∀ v, D v = heatAverage (heatParameterPartial s F v) z) ∧
      HasDerivWithinAt (fun ρ ↦ heatAverage F (ρ, z.2))
        (heatAverage (heatFieldLaplacian F) z / 2) (Icc 0 R) z.1

def HeatAverageSmooth : Prop :=
  FieldJetClosure → HeatAverageSlices → GaussianExponentialMoment →
  RelativeIntegralDerivative → ProductDerivative →
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
    ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) →
  ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty → 0 < R →
  ∀ (F : E × (V → ℝ) → ℝ), ExponentialJetsOn s F →
    ContDiffOn ℝ ∞ (heatAverage F) (Icc 0 R ×ˢ s) ∧
    ∀ n : ℕ, ∃ C : ℝ, ∀ z ∈ Icc 0 R ×ˢ s,
      ‖iteratedFDerivWithin ℝ n (heatAverage F) (Icc 0 R ×ˢ s) z‖ ≤ C

def centeredDifference {E V : Type} (F : E × (V → ℝ) → ℝ)
    (e : E) (x w : V → ℝ) : ℝ :=
  F (e, x + w) - F (e, x)

def CenteredMomentGrowth : Prop :=
  ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E],
  ∀ (s : Set E), Convex ℝ s → (interior s).Nonempty →
  ∀ (F : E × (V → ℝ) → ℝ), BoundedPositiveDerivativesOn (s ×ˢ univ) F →
    let params : Set (ℝ × ℝ × E × (V → ℝ)) := Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (s ×ˢ univ))
    let G (z : (ℝ × ℝ × E × (V → ℝ)) × (V → ℝ)) :=
      centeredDifference F z.1.2.2.1 z.1.2.2.2 z.2
    let W (z : (ℝ × ℝ × E × (V → ℝ)) × (V → ℝ)) :=
      Real.exp (z.1.1 * z.1.2.1 * G z)
    ExponentialJetsOn params W ∧ ExponentialJetsOn params (fun z ↦ G z * W z)

def CenteredTiltIdentity : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (L : ℝ≥0) (R : ℝ), 0 ≤ R → ∃ δ : ℝ, 0 < δ ∧
    ∀ (F : (V → ℝ) → ℝ), LipschitzWith L F →
    ∀ ρ ∈ Icc 0 R, ∀ a ∈ Icc (0 : ℝ) 1, ∀ x : V → ℝ,
      let G (w : V → ℝ) := F (x + w) - F x
      let D (t : ℝ) := gridHeat ρ (fun w ↦ Real.exp (t * a * G w)) 0
      let N (t : ℝ) := gridHeat ρ (fun w ↦ G w * Real.exp (t * a * G w)) 0
      (∀ t ∈ Icc (0 : ℝ) 1, δ ≤ D t) ∧
      Integrable (fun t ↦ N t / D t) (volume.restrict (Icc 0 1)) ∧
      heatTilt a ρ F x = F x + ∫ t in Icc (0 : ℝ) 1, N t / D t

def HeatTiltRegularity {V E : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (R : ℝ) (F : E × (V → ℝ) → ℝ) : Prop :=
  BoundedPositiveDerivativesOn (Icc 0 R ×ˢ (Icc 0 1 ×ˢ (s ×ˢ univ)))
    (fun z : ℝ × ℝ × E × (V → ℝ) ↦ heatTilt z.2.1 z.1
      (fun x ↦ F (z.2.2.1, x)) z.2.2.2)

def HeatTiltSmooth : Prop :=
  GaussianExponentialMoment → RelativeIntegralDerivative →
  RelativeTaylorIntegral → ProductDerivative → FieldJetClosure → HeatAverageSlices →
  HeatAverageSmooth → CenteredMomentGrowth → CenteredTiltIdentity →
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
    ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) →
  ∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty → 0 < R →
  ∀ (F : E × (V → ℝ) → ℝ), BoundedPositiveDerivativesOn (s ×ˢ univ) F →
    HeatTiltRegularity s R F

def TerminalPositiveDerivatives : Prop :=
  ∀ (V : Type) [Fintype V],
    BoundedPositiveDerivativesOn univ
      (fun bx : Coefficients V ↦ Real.log (finitePartition (Sum.elim bx.1 bx.2)))

end Smoothness

section Kernels

def TerminalLipschitz : Prop :=
  ∀ (V : Type) [Fintype V],
    let F (bx : Coefficients V) := Real.log (finitePartition (Sum.elim bx.1 bx.2))
    LipschitzWith (Fintype.card (Bond V) + Fintype.card V : ℝ≥0) F ∧
    ∀ b x i, LipschitzWith 1 (fun s ↦ F (b, Function.update x i s))

def HeatTiltContraction : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (a ρ K : ℝ), 0 ≤ a → 0 ≤ K →
  ∀ (F G : (V → ℝ) → ℝ) (L M : ℝ≥0), LipschitzWith L F → LipschitzWith M G →
    (∀ y, |F y - G y| ≤ K) → ∀ x, |heatTilt a ρ F x - heatTilt a ρ G x| ≤ K

def GridValueLipschitz (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter) (levels : List ℝ) : Prop :=
  let F (bx : Coefficients V) := finiteGridValue bx.1 c ν levels bx.2
  LipschitzWith (Fintype.card (Bond V) + Fintype.card V : ℝ≥0) F ∧
  ∀ b x i, LipschitzWith 1 (fun s ↦ F (b, Function.update x i s))

def RecursionLipschitz : Prop :=
  GaussianExponentialMoment → TerminalLipschitz → HeatTiltContraction →
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter) (levels : List ℝ),
    GridValueLipschitz V c ν levels

def SameTiltValueComposition : Prop :=
  GaussianExponentialMoment → GaussianTranslationConvolution →
  ∀ (V : Type) [Fintype V] (a ρ σ : ℝ), 0 ≤ a → 0 ≤ ρ → 0 ≤ σ →
    ∀ (F : (V → ℝ) → ℝ) (L : ℝ≥0), LipschitzWith L F → ∀ x,
      heatTilt a ρ (heatTilt a σ F) x = heatTilt a (ρ + σ) F x

def IsFieldKernel {V : Type} (K : Coefficients V → Measure (V → ℝ))
    (I : Coefficients V → ((V → ℝ) → ℝ) → ℝ) : Prop :=
  Measurable K ∧ ∀ bx, IsProbabilityMeasure (K bx) ∧
    ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
      Integrable f (K bx) ∧ I bx f = ∫ y, f y ∂K bx

def TiltedStepKernel : Prop :=
  GaussianExponentialMoment →
  (∀ (V : Type) [Fintype V] c ν levels, GridValueLipschitz V c ν levels) →
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter) (q r : ℝ) (tail : List ℝ),
    IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)

def TransitionAlongKernel : Prop :=
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter),
    (∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) →
    ∀ tail levels, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.transitionLawAlong bx.1 c ν tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 c ν tail f levels bx.2)

def TransitionAlongSplit : Prop :=
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter),
    (∀ tail levels : List ℝ,
      Measurable (fun bx : Coefficients V ↦ GRID0.transitionLawAlong bx.1 c ν tail levels bx.2)) →
    ∀ (b : Bond V → ℝ) (front : List ℝ) (r : ℝ) (rest tail : List ℝ) (x : V → ℝ),
      (GRID0.transitionLawAlong b c ν (rest ++ tail) (front ++ [r]) x).bind
          (GRID0.transitionLawAlong b c ν tail (r :: rest)) =
        GRID0.transitionLawAlong b c ν tail (front ++ r :: rest) x

def SameTiltKernelComposition : Prop :=
  GaussianExponentialMoment → GaussianTranslationConvolution → HeatTiltContraction →
  ∀ (V : Type) [Fintype V] (a ρ σ : ℝ), 0 ≤ a → 0 ≤ ρ → 0 ≤ σ →
  ∀ (F : (V → ℝ) → ℝ) (L : ℝ≥0), LipschitzWith L F → ∀ (x : V → ℝ) (curr : ℝ),
    let mid := heatTilt a σ F
    (weightedHeatLaw a ρ x curr mid).bind (fun y ↦ weightedHeatLaw a σ y (mid y) F) =
      weightedHeatLaw a (ρ + σ) x curr F

end Kernels

section Refinement

def EqualTiltGridStepInsertion (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter) : Prop :=
  ∀ (b : Bond V → ℝ) (l m u : ℝ) (tail : List ℝ), l ≤ m → m ≤ u →
    cumulative ν m = cumulative ν l →
    finiteGridValue b c ν (l :: m :: u :: tail) = finiteGridValue b c ν (l :: u :: tail) ∧
    ∀ x, (GRID0.tiltedStepLaw b c ν l m (u :: tail) x).bind
        (GRID0.tiltedStepLaw b c ν m u tail) = GRID0.tiltedStepLaw b c ν l u tail x

def GridStepInsertion : Prop :=
  GaussianExponentialMoment → GaussianTranslationConvolution → HeatTiltContraction →
  SameTiltValueComposition → SameTiltKernelComposition →
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter), 0 ≤ c →
    (∀ levels, GridValueLipschitz V c ν levels) → EqualTiltGridStepInsertion V c ν

def OrderedRefinementInduction : Prop :=
  ∀ (old new : List ℝ), old.Pairwise (· < ·) → new.Pairwise (· < ·) →
    old.head? = new.head? → old.getLast? = new.getLast? → (∀ x ∈ old, x ∈ new) →
    ∀ P : List ℝ → Prop, P old →
      (∀ (pre tail : List ℝ) (l m u : ℝ), (pre ++ l :: m :: u :: tail).Pairwise (· < ·) →
        (∀ x ∈ old, x ∈ pre ++ l :: u :: tail) →
        P (pre ++ l :: u :: tail) → P (pre ++ l :: m :: u :: tail)) → P new

def RefineValid : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    ∀ times : List ℝ, (∀ q ∈ times, q ∈ Icc (0 : ℝ) 1) → (p.refine times).Valid

def GridCDFConstant : Prop :=
  ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
    ∀ l m : ℝ, l ≤ m → (∀ q ∈ levels, q ∉ Ioc l m) → cumulative ν m = cumulative ν l

def PotentialStableUnderRefinement {V : Type} [Fintype V] (p : GRID0.Trial V) : Prop :=
  ∀ levels : List ℝ, IsTrialGrid p.law levels → (∀ q ∈ p.levels, q ∈ levels) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, ({ p with levels := levels } : GRID0.Trial V).potential b q x =
      p.potential b q x

def PotentialRefinement : Prop :=
  OrderedRefinementInduction → GridCDFConstant →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    EqualTiltGridStepInsertion V p.variances.2.1 p.law → PotentialStableUnderRefinement p

def TransitionStableUnderRefinement {V : Type} [Fintype V] (p : GRID0.Trial V) : Prop :=
  ∀ levels : List ℝ, IsTrialGrid p.law levels → (∀ q ∈ p.levels, q ∈ levels) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ b x,
      ({ p with levels := levels } : GRID0.Trial V).transitionLaw b q r x = p.transitionLaw b q r x

def TransitionRefinement : Prop :=
  OrderedRefinementInduction → GridCDFConstant → TransitionAlongSplit →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    EqualTiltGridStepInsertion V p.variances.2.1 p.law →
    (∀ tail levels, Measurable (fun bx : Coefficients V ↦
      GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2)) →
    TransitionStableUnderRefinement p

def TransitionComposition : Prop :=
  RefineValid → TransitionAlongSplit →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid → TransitionStableUnderRefinement p →
    (∀ tail levels, Measurable (fun bx : Coefficients V ↦
      GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2)) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ s ∈ Icc r 1, ∀ b x,
      (p.transitionLaw b q r x).bind (p.transitionLaw b r s) = p.transitionLaw b q s x

def PotentialOnCell {V : Type} [Fintype V] (p : GRID0.Trial V) (l u : ℝ) : Prop :=
  ∀ r ∈ Icc l u, ∀ b x, p.potential b r x =
    heatTilt (cumulative p.law l) (p.variances.2.1 * (u - r)) (p.potential b u) x

def CellPotentialFormula : Prop :=
  GridCDFConstant → RefineValid →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid → PotentialStableUnderRefinement p →
    ∀ l u : ℝ, p.IsCell l u → PotentialOnCell p l u

end Refinement

section CellRegularity

def GridMixtureRegularity (V : Type) [Fintype V] (c : ℝ) (ν η : OrderParameter)
    (levels : List ℝ) : Prop :=
  BoundedPositiveDerivativesOn (Icc (0 : ℝ) 1 ×ˢ univ)
    (fun z : ℝ × Coefficients V ↦ finiteGridValue z.2.1 c (GRID0.mix ν η z.1) levels z.2.2)

def FixedGridMixtureSmooth : Prop :=
  TerminalPositiveDerivatives →
  (∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty → 0 < R →
    ∀ (F : E × (V → ℝ) → ℝ), BoundedPositiveDerivativesOn (s ×ˢ univ) F →
      HeatTiltRegularity s R F) →
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν η : OrderParameter) (levels : List ℝ),
    0 ≤ c → levels.Pairwise (· ≤ ·) → GridMixtureRegularity V c ν η levels

def CellMixtureRegularity {V : Type} [Fintype V] (p : GRID0.Trial V) (η : OrderParameter)
    (l u : ℝ) : Prop :=
  BoundedPositiveDerivativesOn (Icc l u ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
    (fun z : ℝ × ℝ × Coefficients V ↦
      ({ p with law := GRID0.mix p.law η z.2.1 } : GRID0.Trial V).potential z.2.2.1 z.1 z.2.2.2)

def CellMixedSmooth : Prop :=
  (∀ (V E : Type) [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (s : Set E) (R : ℝ), Convex ℝ s → (interior s).Nonempty → 0 < R →
    ∀ (F : E × (V → ℝ) → ℝ), BoundedPositiveDerivativesOn (s ×ˢ univ) F →
      HeatTiltRegularity s R F) →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    (∀ ν η levels, levels.Pairwise (· ≤ ·) → GridMixtureRegularity V p.variances.2.1 ν η levels) →
    ∀ η : OrderParameter, IsTrialGrid η p.levels → ∀ l u : ℝ, p.IsCell l u →
      (∀ θ ∈ Icc (0 : ℝ) 1,
        PotentialOnCell ({ p with law := GRID0.mix p.law η θ } : GRID0.Trial V) l u) →
      CellMixtureRegularity p η l u

def SpatialJetContinuity : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    (∀ l u, p.IsCell l u → CellMixtureRegularity p p.law l u) →
    ContinuousOn (fun z : ℝ × Coefficients V ↦
      (p.potential z.2.1 z.1 z.2.2, p.magnetization z.2.1 z.1 z.2.2,
        p.hessian z.2.1 z.1 z.2.2)) (Icc 0 1 ×ˢ univ)

def MixtureGridSupport : Prop :=
  ∀ (ν η : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels → IsTrialGrid η levels →
    ∀ θ ∈ Icc (0 : ℝ) 1, IsTrialGrid (GRID0.mix ν η θ) levels

end CellRegularity

section Paths

def recordedPathMean {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) :
    (levels : List ℝ) → ((Fin levels.length → V → ℝ) → Config V → ℝ) → (V → ℝ) → ℝ
  | q :: r :: tail, f, x =>
    tiltedGridStep b c ν q r tail x
      (fun y ↦ recordedPathMean b c ν (r :: tail) (fun fields σ ↦ f (Fin.cons x fields) σ) y)
  | [_], f, x => finiteGibbsMean (Sum.elim b x) (f (fun _ ↦ x))
  | [], f, x => finiteGibbsMean (Sum.elim b x) (f (fun j ↦ j.elim0))

def recordedField {V : Type} [Fintype V] (c : ℝ) (levels : List ℝ) (x : V → ℝ)
    (z : Fin (levels.length - 1) → V → ℝ) (k : ℕ) : V → ℝ :=
  x + ∑ j : Fin (levels.length - 1), if j.val < k then
      Real.sqrt (c * ((levels[j.val + 1]?).getD 0 - (levels[j.val]?).getD 0)) • z j else 0

def recordedPathWeight {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ)
    (ν : OrderParameter) (levels : List ℝ) (x : V → ℝ)
    (z : Fin (levels.length - 1) → V → ℝ) (σ : Config V) : ℝ :=
  let X := recordedField c levels x z
  let disorder := Sum.elim b (X (levels.length - 1))
  (∏ j : Fin (levels.length - 1),
    let q := (levels[j.val]?).getD 0
    let r := (levels[j.val + 1]?).getD 0
    let tail := levels.drop (j.val + 2)
    Real.exp (cumulative ν q *
      (finiteGridValue b c ν (r :: tail) (X (j.val + 1)) -
        finiteGridValue b c ν (q :: r :: tail) (X j.val)))) *
  (Real.exp (finiteExponent disorder σ) / finitePartition disorder)

def pathNoiseBlocks {V : Type} [Fintype V] (p : GRID0.Trial V) (z : p.Noise → ℝ) :
    Disorder V × (Fin (p.levels.length - 1) → V → ℝ) :=
  (Sum.elim (p.rawBonds z) (p.rawField z 0), fun j i ↦ z (.inr (⟨j.val + 1, by omega⟩, i)))

def gaussianRows (V : Type) [Fintype V] (n : ℕ) : Measure (Fin n → V → ℝ) :=
  Measure.pi fun _ : Fin n ↦ standardGaussianVector V

def PathRawBlocks : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    MeasurePreserving (pathNoiseBlocks p) (standardGaussianVector p.Noise)
      ((gridDisorderLaw p.variances.1 p.variances.2.2).prod (gaussianRows V (p.levels.length - 1)))

def PathRawEvaluation : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid → ∀ z : p.Noise → ℝ,
    let data := pathNoiseBlocks p z
    let b := fun e ↦ data.1 (.inl e)
    let x := fieldValue data.1
    (∀ j : Fin p.levels.length, p.rawField z p.levels[j] =
      recordedField p.variances.2.1 p.levels x data.2 j.val) ∧
    ∀ σ, p.pathWeight z σ =
      recordedPathWeight b p.variances.2.1 p.law p.levels x data.2 σ

def RecordedPathBounds : Prop :=
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter),
    (∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) →
    ∀ (levels : List ℝ) (f : (Bond V → ℝ) × (Fin levels.length → V → ℝ) × Config V → ℝ),
      Measurable f → ∀ C : ℝ, (∀ y, |f y| ≤ C) →
      let I (bx : Coefficients V) :=
        recordedPathMean bx.1 c ν levels (fun xs σ ↦ f (bx.1, xs, σ)) bx.2
      Measurable I ∧ ∀ bx, |I bx| ≤ C

def RecordedRowIntegrals (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter)
    (levels : List ℝ) : Prop :=
  ∀ b x (f : (Fin levels.length → V → ℝ) × Config V → ℝ), Measurable f →
    (∃ C : ℝ, ∀ y, |f y| ≤ C) →
    let G (zσ : (Fin (levels.length - 1) → V → ℝ) × Config V) :=
      recordedPathWeight b c ν levels x zσ.1 zσ.2 *
        f ((fun j ↦ recordedField c levels x zσ.1 j.val), zσ.2)
    let μ := (gaussianRows V (levels.length - 1)).prod Measure.count
    Integrable G μ ∧ ∫ zσ, G zσ ∂μ = recordedPathMean b c ν levels (fun ys σ ↦ f (ys, σ)) x

def RecordedGaussianIntegration : Prop :=
  RecordedPathBounds →
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter),
    (∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) →
    ∀ levels : List ℝ, levels ≠ [] → RecordedRowIntegrals V c ν levels

def PathLawIntegrals {V : Type} [Fintype V] (p : GRID0.Trial V) : Prop :=
  ∀ f : (Bond V → ℝ) × (Fin p.levels.length → V → ℝ) × Config V → ℝ,
    Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
    let G (zσ : (p.Noise → ℝ) × Config V) :=
      f (p.rawBonds zσ.1, (fun j ↦ p.rawField zσ.1 p.levels[j]), zσ.2)
    Integrable G p.pathLaw ∧ (∫ zσ, G zσ ∂p.pathLaw) =
      ∫ disorder, recordedPathMean (fun e ↦ disorder (.inl e)) p.variances.2.1 p.law p.levels
        (fun ys σ ↦ f ((fun e ↦ disorder (.inl e)), ys, σ)) (fieldValue disorder)
        ∂gridDisorderLaw p.variances.1 p.variances.2.2

def PathRepresentation : Prop :=
  PathRawBlocks → PathRawEvaluation →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    RecordedRowIntegrals V p.variances.2.1 p.law p.levels →
    (∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦
        GRID0.tiltedStepLaw bx.1 p.variances.2.1 p.law q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 p.variances.2.1 p.law q r tail bx.2)) →
    IsProbabilityMeasure p.pathLaw ∧ PathLawIntegrals p

def RecordedPathInsertion : Prop :=
  RecordedPathBounds →
  ∀ (V : Type) [Fintype V] (c : ℝ) (ν : OrderParameter),
    EqualTiltGridStepInsertion V c ν →
    (∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) →
    ∀ (pre tail : List ℝ) (l m u : ℝ), cumulative ν m = cumulative ν l →
    let old := pre ++ l :: u :: tail
    let new := pre ++ l :: m :: u :: tail
    new.Pairwise (· < ·) →
    ∀ (e : Fin old.length → Fin new.length), (∀ j, new[e j] = old[j]) →
    ∀ (f : (Fin old.length → V → ℝ) × Config V → ℝ), Measurable f →
      (∃ C : ℝ, ∀ y, |f y| ≤ C) → ∀ b x,
      recordedPathMean b c ν new (fun ys σ ↦ f (ys ∘ e, σ)) x =
        recordedPathMean b c ν old (fun ys σ ↦ f (ys, σ)) x

def ObservationRefinement : Prop :=
  OrderedRefinementInduction → GridCDFConstant → RecordedPathInsertion → RecordedPathBounds →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    EqualTiltGridStepInsertion V p.variances.2.1 p.law →
    (∀ q r tail, IsFieldKernel (fun bx : Coefficients V ↦
        GRID0.tiltedStepLaw bx.1 p.variances.2.1 p.law q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 p.variances.2.1 p.law q r tail bx.2)) →
    (∀ levels, IsTrialGrid p.law levels → PathLawIntegrals ({ p with levels := levels } : GRID0.Trial V)) →
    ∀ levels : List ℝ, IsTrialGrid p.law levels → (∀ q ∈ p.levels, q ∈ levels) →
      ∀ times : List ℝ, (∀ q ∈ times, q ∈ p.levels) →
        ({ p with levels := levels } : GRID0.Trial V).observationLaw times = p.observationLaw times

def TrialExpectationsAsKernels : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      IsFieldKernel (fun bx : Coefficients V ↦ p.transitionLaw bx.1 q r bx.2)
        (fun bx ↦ p.transition bx.1 q r bx.2)) →
    ∀ q ∈ Icc (0 : ℝ) 1,
      (∀ f : Coefficients V → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        p.expectAt q (fun b x ↦ f (b, x)) =
          ∫ disorder, (∫ x, f ((fun e ↦ disorder (.inl e)), x)
            ∂p.transitionLaw (fun e ↦ disorder (.inl e)) 0 q (fieldValue disorder))
            ∂gridDisorderLaw p.variances.1 p.variances.2.2) ∧
      ∀ b x (f : Config V → ℝ),
        p.continuation b q x f =
          ∫ y, finiteGibbsMean (Sum.elim b y) f ∂p.transitionLaw b q 1 x

def RecordedPathTwoCuts : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    ∀ i j : Fin p.levels.length, i ≤ j →
    ∀ b x (f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ),
      let q := p.levels[i]
      let r := p.levels[j]
      recordedPathMean b p.variances.2.1 p.law p.levels (fun ys σ ↦ f (b, ys i, ys j, σ)) x =
        gridHistoryMean b p.variances.2.1 p.law (p.tailAt q)
          (fun y ↦ p.transition b q r y (fun z ↦ p.continuation b r z (fun σ ↦ f (b, y, z, σ))))
          (p.levels.filter (fun s ↦ s < q) ++ [q]) x

def TwoObservationFormula : Prop :=
  RefineValid → TrialExpectationsAsKernels → RecordedPathTwoCuts →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid → TransitionStableUnderRefinement p →
    (∀ levels, IsTrialGrid p.law levels → PathLawIntegrals ({ p with levels := levels } : GRID0.Trial V)) →
    (∀ tail levels, IsFieldKernel (fun bx : Coefficients V ↦
        GRID0.transitionLawAlong bx.1 p.variances.2.1 p.law tail levels bx.2)
      (fun bx f ↦ gridHistoryMean bx.1 p.variances.2.1 p.law tail f levels bx.2)) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      ∀ f : (Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V → ℝ,
        Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        let p' := p.refine [q, r]
        (∫ zσ, f (p'.rawBonds zσ.1, p'.rawField zσ.1 q, p'.rawField zσ.1 r, zσ.2) ∂p'.pathLaw) =
          p.expectAt q (fun b x ↦ p.transition b q r x
            (fun y ↦ p.continuation b r y (fun σ ↦ f (b, x, y, σ))))

end Paths

section VarianceContinuity

def GridValueVarianceRegularity (V : Type) [Fintype V] (ν : OrderParameter) (levels : List ℝ) : Prop :=
  let U (z : ℝ × Coefficients V) := finiteGridValue z.2.1 z.1 ν levels z.2.2
  ContinuousOn U (Ici 0 ×ˢ univ) ∧ ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
    ∀ c ∈ Icc 0 R, ∀ bx, |U (c, bx)| ≤ C * (1 + ‖bx‖)

def RecursionVarianceContinuity : Prop :=
  GaussianExponentialMoment →
  (∀ (V : Type) [Fintype V] c ν levels, GridValueLipschitz V c ν levels) →
  ∀ (V : Type) [Fintype V] (ν : OrderParameter) (levels : List ℝ),
    GridValueVarianceRegularity V ν levels

def EnergyAndIntegrability : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    (∀ levels, GridValueVarianceRegularity V p.law levels) →
    (∀ q ∈ Icc (0 : ℝ) 1,
      Integrable (fun disorder : Disorder V ↦ p.potential (fun e ↦ disorder (.inl e)) q (fieldValue disorder))
        (gridDisorderLaw p.variances.1 p.variances.2.2)) ∧
    ContinuousOn (fun v : GRID0.Variances V ↦ ({ p with variances := v } : GRID0.Trial V).energy)
      {v | v.Feasible}

def ContinuousTiltedStep (V : Type) [Fintype V] (ν : OrderParameter) (q r : ℝ) (tail : List ℝ) : Prop :=
  ∀ f : (ℝ × Coefficients V) × (V → ℝ) → ℝ,
    ContinuousOn f ((Ici (0 : ℝ) ×ˢ univ) ×ˢ univ) →
    (∃ M : ℝ, ∀ z ∈ (Ici (0 : ℝ) ×ˢ univ) ×ˢ univ, |f z| ≤ M) →
    ContinuousOn (fun z : ℝ × Coefficients V ↦
      tiltedGridStep z.2.1 z.1 ν q r tail z.2.2 (fun y ↦ f (z, y))) (Ici 0 ×ˢ univ)

def TiltedStepContinuous : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (ν : OrderParameter),
    (∀ c levels, GridValueLipschitz V c ν levels) →
    (∀ levels, GridValueVarianceRegularity V ν levels) →
    ∀ q r tail, ContinuousTiltedStep V ν q r tail

def ContinuousHistoryMean (V : Type) [Fintype V] (ν : OrderParameter) : Prop :=
  ∀ (tail levels : List ℝ) (f : ℝ × Coefficients V → ℝ),
    ContinuousOn f (Ici 0 ×ˢ univ) → ∀ M : ℝ, (∀ z ∈ Ici 0 ×ˢ univ, |f z| ≤ M) →
    let I (z : ℝ × Coefficients V) := gridHistoryMean z.2.1 z.1 ν tail
      (fun y ↦ f (z.1, z.2.1, y)) levels z.2.2
    ContinuousOn I (Ici 0 ×ˢ univ) ∧ ∀ z ∈ Ici 0 ×ˢ univ, |I z| ≤ M

def HistoryVarianceContinuity : Prop :=
  ∀ (V : Type) [Fintype V] (ν : OrderParameter),
    (∀ q r tail, ContinuousTiltedStep V ν q r tail) →
    (∀ c q r tail, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) →
    ContinuousHistoryMean V ν

def ContinuousContinuationProbabilities (V : Type) [Fintype V] (ν : OrderParameter) : Prop :=
  ∀ (levels : List ℝ) (σ : Config V),
    let P (z : ℝ × Coefficients V) :=
      gridContinuationMean z.2.1 z.1 ν (fun τ ↦ if τ = σ then 1 else 0) levels z.2.2
    ContinuousOn P (Ici 0 ×ˢ univ) ∧ ∀ z ∈ Ici 0 ×ˢ univ, P z ∈ Icc (0 : ℝ) 1

def ContinuationProbabilityContinuity : Prop :=
  ∀ (V : Type) [Fintype V] (ν : OrderParameter),
    (∀ q r tail, ContinuousTiltedStep V ν q r tail) →
    (∀ c q r tail, IsFieldKernel (fun bx : Coefficients V ↦ GRID0.tiltedStepLaw bx.1 c ν q r tail bx.2)
      (fun bx ↦ tiltedGridStep bx.1 c ν q r tail bx.2)) →
    ContinuousContinuationProbabilities V ν

def ReplicaVarianceContinuity : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    ContinuousHistoryMean V p.law → ContinuousContinuationProbabilities V p.law →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ f : GRID0.Variances V → Config V → Config V → ℝ,
    (∀ σ τ, ContinuousOn (fun v ↦ f v σ τ) {v | v.Feasible}) →
      ContinuousOn (fun v : GRID0.Variances V ↦ ({ p with variances := v } : GRID0.Trial V).replicaAt q (f v))
        {v | v.Feasible}

end VarianceContinuity

section Generator

def HeatSpatialLaplacian : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
  ∀ ρ : ℝ, 0 ≤ ρ → ContDiff ℝ 2 (gridHeat ρ f) ∧
    ∀ x, GRID0.fieldLaplacian (gridHeat ρ f) x = gridHeat ρ (GRID0.fieldLaplacian f) x

def backwardRate {V : Type} [Fintype V] (p : GRID0.Trial V) (b : Bond V → ℝ)
    (a r : ℝ) (y : V → ℝ) : ℝ :=
  -(p.variances.2.1 / 2) * (GRID0.fieldLaplacian (p.potential b r) y +
    a * ∑ i, (p.magnetization b r y i) ^ 2)

def BackwardHeatOnCell {V : Type} [Fintype V] (p : GRID0.Trial V) (l u : ℝ) : Prop :=
  ∀ r ∈ Icc l u, ∀ b x, HasDerivWithinAt (fun v ↦ p.potential b v x)
    (backwardRate p b (cumulative p.law l) r x) (Icc l u) r

def BackwardCellEquation : Prop :=
  GaussianExponentialMoment → HeatSpatialLaplacian →
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
    ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    ∀ l u : ℝ, p.IsCell l u → PotentialOnCell p l u → CellMixtureRegularity p p.law l u →
      BackwardHeatOnCell p l u

def IsExponentialTransitionTest {V : Type} [Fintype V] (l u : ℝ)
    (f dt : ℝ → (V → ℝ) → ℝ) : Prop :=
  (∀ r ∈ Icc l u, ContDiff ℝ 2 (f r) ∧
    ∀ x, HasDerivWithinAt (fun t ↦ f t x) (dt r x) (Icc l u) r) ∧
  ContinuousOn (fun z : ℝ × (V → ℝ) ↦
    (f z.1 z.2, dt z.1 z.2, GRID0.coordinatePartial (f z.1) z.2, GRID0.fieldHessian (f z.1) z.2))
    (Icc l u ×ˢ univ) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc l u, ∀ x,
    let K := C * Real.exp (C * ‖x‖)
    |f r x| ≤ K ∧ |dt r x| ≤ K ∧ (∀ i, |GRID0.coordinatePartial (f r) x i| ≤ K) ∧
      (∀ i j, |GRID0.fieldHessian (f r) x i j| ≤ K)

def MovingHeatDerivative : Prop :=
  GaussianExponentialMoment →
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
    ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) →
  ∀ (V : Type) [Fintype V] (l u c : ℝ), l < u → 0 ≤ c →
  ∀ (f dt : ℝ → (V → ℝ) → ℝ), IsExponentialTransitionTest l u f dt →
  ∀ r ∈ Icc l u, ∀ x,
    HasDerivWithinAt (fun t ↦ gridHeat (c * (t - l)) (f t) x)
      (gridHeat (c * (r - l)) (fun y ↦ dt r y + c / 2 * GRID0.fieldLaplacian (f r) y) x) (Icc l u) r

def GeneratorProductRule : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
  ∀ l u : ℝ, p.IsCell l u → CellMixtureRegularity p p.law l u → BackwardHeatOnCell p l u →
  ∀ (f dt : ℝ → (V → ℝ) → ℝ), GRID0.IsTransitionTest l u f dt → ∀ b,
    let a := cumulative p.law l
    let g (r : ℝ) (y : V → ℝ) := Real.exp (a * p.potential b r y)
    let F (r : ℝ) (y : V → ℝ) := g r y * f r y
    let Dt (r : ℝ) (y : V → ℝ) := g r y * (dt r y + a * backwardRate p b a r y * f r y)
    IsExponentialTransitionTest l u F Dt ∧ ∀ r ∈ Icc l u, ∀ y,
      Dt r y + p.variances.2.1 / 2 * GRID0.fieldLaplacian (F r) y =
        g r y * p.generator b a f dt r y

def ForwardHeatOnCell {V : Type} [Fintype V] (p : GRID0.Trial V) (l u : ℝ) : Prop :=
  ∀ q ∈ Ico l u, ∀ r ∈ Icc q u,
    ∀ (f dt : ℝ → (V → ℝ) → ℝ), GRID0.IsTransitionTest l u f dt → ∀ b x,
      HasDerivWithinAt (fun v ↦ p.transition b q v x (f v))
        (p.transition b q r x (p.generator b (cumulative p.law l) f dt r)) (Icc q u) r

def CellTransitionDerivative : Prop :=
  GridCDFConstant → GaussianExponentialMoment → MovingHeatDerivative → GeneratorProductRule →
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), IsHeatTest f →
    ∀ x ρ, 0 ≤ ρ → HasGridHeatDerivative f x ρ) →
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    (∀ l u : ℝ, p.IsCell l u → PotentialOnCell p l u) →
    ∀ l u : ℝ, p.IsCell l u → CellMixtureRegularity p p.law l u → BackwardHeatOnCell p l u →
      ForwardHeatOnCell p l u

def TransitionDerivative : Prop :=
  ∀ (V : Type) [Fintype V] (p : GRID0.Trial V), p.Valid →
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      IsFieldKernel (fun bx : Coefficients V ↦ p.transitionLaw bx.1 q r bx.2)
        (fun bx ↦ p.transition bx.1 q r bx.2)) →
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ s ∈ Icc r 1, ∀ b x,
      (p.transitionLaw b q r x).bind (p.transitionLaw b r s) = p.transitionLaw b q s x) →
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ b x i, |p.magnetization b q x i| ≤ 1) →
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ b, Continuous (p.magnetization b q)) →
    (∀ l u : ℝ, p.IsCell l u → ForwardHeatOnCell p l u) →
    ∀ l u : ℝ, p.IsCell l u → ∀ q ∈ Ico (0 : ℝ) u, ∀ r ∈ Icc (max q l) u,
      ∀ (f dt : ℝ → (V → ℝ) → ℝ), GRID0.IsTransitionTest l u f dt → ∀ b x,
        HasDerivWithinAt (fun v ↦ p.transition b q v x (f v))
          (p.transition b q r x (p.generator b (cumulative p.law l) f dt r)) (Icc (max q l) u) r

end Generator

end

end SpinGlass.BP.GK
