-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GS

open GRID0 MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ContDiff ENNReal Interval Topology

noncomputable section

def mixtureTrial {V : Type} (p : Trial V) (η : OrderParameter) (θ : ℝ) : Trial V :=
  { p with law := mix p.law η θ }

def massDirection {V : Type} [Fintype V] (p : Trial V) (η : OrderParameter)
    (b : Bond V → ℝ) (q : ℝ) (x : V → ℝ) : ℝ :=
  derivWithin (fun θ ↦ (mixtureTrial p η θ).potential b q x) (Icc 0 1) 0

def massDirectionTime {V : Type} [Fintype V] (p : Trial V) (η : OrderParameter)
    (b : Bond V → ℝ) (l u r : ℝ) (x : V → ℝ) : ℝ :=
  derivWithin (fun s ↦ massDirection p η b s x) (Icc l u) r

def conditionalGradientEnergy {V : Type} [Fintype V] (p : Trial V)
    (b : Bond V → ℝ) (q r : ℝ) (x : V → ℝ) : ℝ :=
  p.transition b q r x (fun y ↦ ∑ i, (p.magnetization b r y i) ^ 2)

def historyLaw {V : Type} [Fintype V] (p : Trial V) (q : ℝ) :
    Measure ((Bond V → ℝ) × (V → ℝ)) :=
  (gridDisorderLaw p.variances.1 p.variances.2.2).bind fun disorder ↦
    (p.transitionLaw (fun e ↦ disorder (.inl e)) 0 q (fieldValue disorder)).map
      (fun y ↦ ((fun e ↦ disorder (.inl e)), y))

def HasTrialEnergyVariation {V : Type} [Fintype V] (p : Trial V) (η : OrderParameter) : Prop :=
  let gap (r : ℝ) := cumulative η r - cumulative p.law r
  let d := (p.variances.2.1 / 2) * (∫ r in (0 : ℝ)..1, gap r * (p.meanOverlap r - r))
  IntervalIntegrable (fun r ↦ gap r * (p.meanOverlap r - r)) volume 0 1 ∧
  HasDerivWithinAt (fun θ ↦ (mixtureTrial p η θ).energy) d (Icc 0 1) 0 ∧
  d = (p.variances.2.1 / 2) * (∫ r : Icc (0 : ℝ) 1, p.massVariationLowerTail r ∂(η : Measure _) -
    ∫ r : Icc (0 : ℝ) 1, p.massVariationLowerTail r ∂(p.law : Measure _))

def NeighborSigns (M : ℝ → ℝ) (q δ : ℝ) : Prop :=
  (q < 1 → q + δ ≤ 1 ∧ (∫ r in q..(q + δ), (M r - r)) ≤ 0) ∧
  (0 < q → 0 ≤ q - δ ∧ 0 ≤ ∫ r in (q - δ)..q, (M r - r))

def conditionalHessian {V : Type} [Fintype V] (p : Trial V)
    (b : Bond V → ℝ) (q r : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ p.transition b q r x (fun y ↦ p.hessian b r y i j)

def conditionalHessianSquare {V : Type} [Fintype V] (p : Trial V)
    (b : Bond V → ℝ) (q r : ℝ) (x : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ p.transition b q r x (fun y ↦ (p.hessian b r y * p.hessian b r y) i j)

def GridMixture : Prop :=
  ∀ (ν η : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels → IsTrialGrid η levels →
    mix ν η 0 = ν ∧ mix ν η 1 = η ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, IsTrialGrid (mix ν η θ) levels ∧
      ∀ r : ℝ, cumulative (mix ν η θ) r = (1 - θ) * cumulative ν r + θ * cumulative η r

def GridCellIntegration : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc a 1, ∀ (F g : ℝ → ℝ),
      (∀ l u : ℝ, p.IsCell l u → a ≤ l → u ≤ b →
        ContinuousOn F (Icc l u) ∧ IntervalIntegrable g volume l u ∧
          ∀ r ∈ Ioo l u, HasDerivAt F (g r) r) →
      IntervalIntegrable g volume a b ∧ (∫ r in a..b, g r) = F b - F a

def InitialHistoryFormula : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ f : (Bond V → ℝ) → (V → ℝ) → ℝ,
      p.expectAt q f = ∫ disorder, p.transition (fun e ↦ disorder (.inl e)) 0 q (fieldValue disorder)
        (f (fun e ↦ disorder (.inl e))) ∂gridDisorderLaw p.variances.1 p.variances.2.2

def BoundedTransitionTest : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      ∀ (f : ((Bond V → ℝ) × (V → ℝ)) → ℝ), Measurable f →
        ∀ (C : ℝ), (∀ z, |f z| ≤ C) →
          let F (z : (Bond V → ℝ) × (V → ℝ)) :=
            p.transition z.1 q r z.2 (fun y ↦ f (z.1, y))
          Measurable F ∧ ∀ z, |F z| ≤ C

def HistoryLawExpectation : Prop :=
  GridKernel → InitialHistoryFormula →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, IsProbabilityMeasure (historyLaw p q) ∧
      ∀ (f : ((Bond V → ℝ) × (V → ℝ)) → ℝ), Measurable f → (∃ C : ℝ, ∀ z, |f z| ≤ C) →
        Integrable f (historyLaw p q) ∧ p.expectAt q (fun b x ↦ f (b, x)) = ∫ z, f z ∂historyLaw p q

def HistoryTower : Prop :=
  GridKernel → InitialHistoryFormula →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      ∀ (f : ((Bond V → ℝ) × (V → ℝ)) → ℝ), Measurable f → (∃ C : ℝ, ∀ z, |f z| ≤ C) →
        p.expectAt q (fun b x ↦ p.transition b q r x (fun y ↦ f (b, y))) =
          p.expectAt r (fun b x ↦ f (b, x))

def MassDirectionRegularity : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    ∀ l u : ℝ, p.IsCell l u →
      (∀ b, IsTransitionTest l u (massDirection p η b) (massDirectionTime p η b l u)) ∧
      (∀ r ∈ Icc l u, Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ massDirection p η z.1 r z.2)) ∧
      ∃ C : ℝ, ∀ r ∈ Icc l u, ∀ b x, ∀ θ ∈ Icc (0 : ℝ) 1,
        let U (s : ℝ) := (mixtureTrial p η s).potential b r x
        DifferentiableWithinAt ℝ U (Icc 0 1) θ ∧ |derivWithin U (Icc 0 1) θ| ≤ C

def MassDirectionTimeDerivative : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    ∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u, ∀ b x,
      HasDerivWithinAt (fun θ ↦ derivWithin (fun s ↦ (mixtureTrial p η θ).potential b s x)
        (Icc l u) r) (massDirectionTime p η b l u r x) (Icc 0 1) 0

def MassDirectionGradientDerivative : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    ∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u, ∀ b x i,
      HasDerivWithinAt (fun θ ↦ (mixtureTrial p η θ).magnetization b r x i)
        (coordinatePartial (massDirection p η b r) x i) (Icc 0 1) 0

def MassDirectionLaplacianDerivative : Prop :=
  GridKernel → MassDirectionGradientDerivative →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    ∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u, ∀ b x,
      HasDerivWithinAt (fun θ ↦ fieldLaplacian ((mixtureTrial p η θ).potential b r) x)
        (fieldLaplacian (massDirection p η b r) x) (Icc 0 1) 0

def LinearizedCellGenerator : Prop :=
  GridKernel → GridMixture → MassDirectionTimeDerivative → MassDirectionGradientDerivative →
  MassDirectionLaplacianDerivative →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    ∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u, ∀ b x,
      p.generator b (cumulative p.law l) (massDirection p η b) (massDirectionTime p η b l u) r x =
        -(p.variances.2.1 / 2) * (cumulative η l - cumulative p.law l) *
          ∑ i, (p.magnetization b r x i) ^ 2

def ConditionalGradientEnergy : Prop :=
  GridKernel → GridCovariance → BoundedTransitionTest →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ q ∈ Icc (0 : ℝ) 1,
    Measurable (fun z : Icc q 1 × ((Bond V → ℝ) × (V → ℝ)) ↦
      conditionalGradientEnergy p z.2.1 q z.1 z.2.2) ∧
    (∀ b x, ContinuousOn (fun r ↦ conditionalGradientEnergy p b q r x) (Icc q 1)) ∧
    ∀ r ∈ Icc q 1, ∀ b x, conditionalGradientEnergy p b q r x ∈ Icc 0 (Fintype.card V : ℝ)

def ConditionalMassVariation : Prop :=
  GridKernel → GridCellIntegration → MassDirectionRegularity →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    (∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u, ∀ b x,
      p.generator b (cumulative p.law l) (massDirection p η b) (massDirectionTime p η b l u) r x =
        -(p.variances.2.1 / 2) * (cumulative η l - cumulative p.law l) *
          ∑ i, (p.magnetization b r x i) ^ 2) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x,
      ContinuousOn (fun r ↦ conditionalGradientEnergy p b q r x) (Icc q 1) →
      let source (r : ℝ) := (cumulative η r - cumulative p.law r) * conditionalGradientEnergy p b q r x
      IntervalIntegrable source volume q 1 ∧
      HasDerivWithinAt (fun θ ↦ (mixtureTrial p η θ).potential b q x)
        ((p.variances.2.1 / 2) * (∫ r in q..1, source r)) (Icc 0 1) 0

def AveragedInitialVariation : Prop :=
  GridKernel → GridMixture → MassDirectionRegularity → InitialHistoryFormula →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    HasDerivWithinAt
      (fun θ ↦ p.expectAt 0 (fun b x ↦ (mixtureTrial p η θ).potential b 0 x) / Fintype.card V)
      (p.expectAt 0 (fun b x ↦ massDirection p η b 0 x) / Fintype.card V) (Icc 0 1) 0

def AverageConditionalVariation : Prop :=
  GridKernel → GridCovariance → InitialHistoryFormula →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ η : OrderParameter, IsTrialGrid η p.levels →
    Measurable (fun z : Icc (0 : ℝ) 1 × ((Bond V → ℝ) × (V → ℝ)) ↦
      conditionalGradientEnergy p z.2.1 0 z.1 z.2.2) →
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ b x, conditionalGradientEnergy p b 0 r x ∈ Icc 0 (Fintype.card V : ℝ)) →
    (∀ b x, massDirection p η b 0 x = (p.variances.2.1 / 2) *
      (∫ r in (0 : ℝ)..1, (cumulative η r - cumulative p.law r) * conditionalGradientEnergy p b 0 r x)) →
    let source (r : ℝ) := (cumulative η r - cumulative p.law r) * p.meanOverlap r
    IntervalIntegrable source volume 0 1 ∧
    p.expectAt 0 (fun b x ↦ massDirection p η b 0 x) / Fintype.card V =
      (p.variances.2.1 / 2) * (∫ r in (0 : ℝ)..1, source r)

def MassPenaltyDerivative : Prop :=
  GridMixture →
  ∀ (ν η : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels → IsTrialGrid η levels →
    let f (r : ℝ) := (cumulative η r - cumulative ν r) * r
    IntervalIntegrable f volume 0 1 ∧
    HasDerivWithinAt (fun θ ↦ ∫ r in (0 : ℝ)..1, r * cumulative (mix ν η θ) r)
      (∫ r in (0 : ℝ)..1, f r) (Icc 0 1) 0

def CdfTailPairing : Prop :=
  ∀ (f : ℝ → ℝ), ContinuousOn f (Icc (0 : ℝ) 1) → ∀ (ν η : OrderParameter),
    let K (q : Icc (0 : ℝ) 1) := ∫ r in (q : ℝ)..1, f r
    Integrable K (ν : Measure _) ∧ Integrable K (η : Measure _) ∧
    (∫ r in (0 : ℝ)..1, (cumulative η r - cumulative ν r) * f r) =
      (∫ q, K q ∂(η : Measure _)) - ∫ q, K q ∂(ν : Measure _)

def GridLawsCompact : Prop :=
  ∀ (levels : List ℝ), IsGrid levels →
    IsCompact {ν : OrderParameter | IsTrialGrid ν levels} ∧ {ν : OrderParameter | IsTrialGrid ν levels}.Nonempty

def EnergyMixtureBound : Prop :=
  GridKernel → GridCovariance → GridMixture →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    (∀ (p' : Trial V), p'.Valid → p'.variances = p.variances → p'.levels = p.levels →
      ∀ η : OrderParameter, IsTrialGrid η p.levels → HasTrialEnergyVariation p' η) →
    ∀ η : OrderParameter, IsTrialGrid η p.levels →
      |(Trial.mk p.variances η p.levels).energy - p.energy| ≤
        (p.variances.2.1 / 2) * (∫ r in (0 : ℝ)..1, |cumulative η r - cumulative p.law r|)

def FixedGridEnergyContinuous : Prop :=
  ∀ (V : Type) [Fintype V] (v : Variances V) (levels : List ℝ), IsGrid levels →
    (∀ (ν η : OrderParameter), IsTrialGrid ν levels → IsTrialGrid η levels →
      |(Trial.mk v η levels).energy - (Trial.mk v ν levels).energy| ≤
        (v.2.1 / 2) * (∫ r in (0 : ℝ)..1, |cumulative η r - cumulative ν r|)) →
    ContinuousOn (fun ν ↦ (Trial.mk v ν levels).energy) {ν | IsTrialGrid ν levels}

def SupportTailOptimal : Prop :=
  GridMixture →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → 0 < p.variances.2.1 → p.minimizes →
    ContinuousOn p.meanOverlap (Icc (0 : ℝ) 1) →
    (∀ η : OrderParameter, IsTrialGrid η p.levels → HasTrialEnergyVariation p η) →
    ∀ q : Icc (0 : ℝ) 1, 0 < atom p.law q →
      ∀ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ p.levels → p.massVariationLowerTail q ≤ p.massVariationLowerTail s

def UniformGridNeighbors : Prop :=
  ∀ (V : Type) (p : Trial V) (n : ℕ), p.levels = scalarTrialNodes n →
    ∀ q : Icc (0 : ℝ) 1, (q : ℝ) ∈ p.levels →
      let δ := 1 / ((n : ℝ) + 1)
      ((q : ℝ) < 1 → (q : ℝ) + δ ∈ p.levels ∧ p.IsCell q ((q : ℝ) + δ)) ∧
      (0 < (q : ℝ) → (q : ℝ) - δ ∈ p.levels ∧ p.IsCell ((q : ℝ) - δ) q)

def NeighborIntegralSigns : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V) (q : Icc (0 : ℝ) 1) (δ : ℝ),
    ContinuousOn p.meanOverlap (Icc (0 : ℝ) 1) →
    ((q : ℝ) < 1 → (q : ℝ) + δ ∈ p.levels ∧ p.IsCell q ((q : ℝ) + δ)) →
    (0 < (q : ℝ) → (q : ℝ) - δ ∈ p.levels ∧ p.IsCell ((q : ℝ) - δ) q) →
    (∀ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ p.levels → p.massVariationLowerTail q ≤ p.massVariationLowerTail s) →
    NeighborSigns p.meanOverlap q δ

def HalfMeshFromNeighborSigns : Prop :=
  ∀ (M : ℝ → ℝ) (q δ : ℝ), q ∈ Icc (0 : ℝ) 1 → 0 < δ →
    ContinuousOn M (Icc 0 1) → MonotoneOn M (Icc 0 1) →
    (∀ r ∈ Icc (0 : ℝ) 1, M r ∈ Icc 0 1) → NeighborSigns M q δ → |M q - q| ≤ δ / 2

def CellOverlapArea : Prop :=
  ∀ (M S : ℝ → ℝ) (a b : ℝ), a < b → ContinuousOn S (Icc a b) →
    (∀ r ∈ Icc a b, HasDerivWithinAt M (S r) (Icc a b) r) →
    (∫ r in a..b, (M r - r)) = (b - a) * (M a - a) - (b - a) ^ 2 / 2 +
      (∫ r in a..b, (b - r) * S r) ∧
    (∫ r in a..b, (M r - r)) = (b - a) * (M b - b) + (b - a) ^ 2 / 2 -
      (∫ r in a..b, (r - a) * S r)

def ForwardTriangleBound : Prop :=
  CellOverlapArea →
  ∀ (M S : ℝ → ℝ) (q δ : ℝ), q ∈ Ico (0 : ℝ) 1 → 0 < δ →
    0 ≤ M 0 → ContinuousOn S (Icc 0 1) → MonotoneOn M (Icc 0 1) → NeighborSigns M q δ →
    (∀ r ∈ Icc q (q + δ), HasDerivWithinAt M (S r) (Icc q (q + δ)) r) →
    (0 < q → ∀ r ∈ Icc (q - δ) q, HasDerivWithinAt M (S r) (Icc (q - δ) q) r) →
    (∫ r in q..(q + δ), (q + δ - r) * S r) ≤ δ ^ 2

def HessianSquareBound : Prop :=
  ∀ (V : Type) [Fintype V] (A : Matrix V V ℝ) (R : ℝ), 0 ≤ R →
    A.PosSemidef → (R • (1 : Matrix V V ℝ) - A).PosSemidef →
    (R • A - A * A).PosSemidef ∧ ∀ i j, |A i j| ≤ R

def HessianTestBounds : Prop :=
  GridKernel → GridCovariance → HessianSquareBound →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ r ∈ Icc (0 : ℝ) 1,
    Continuous (fun z : (Bond V → ℝ) × (V → ℝ) ↦ p.hessian z.1 r z.2) ∧
    ∀ b x,
      let D := p.hessian b r x
      let R := (Fintype.card V : ℝ)
      D.PosSemidef ∧ (R • D - D * D).PosSemidef ∧ ∀ i j, |D i j| ≤ R

def ConditionalHessianOrder : Prop :=
  GridKernel → GridCovariance → HessianSquareBound → HessianTestBounds →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ b x,
      (conditionalHessian p b q r x).PosSemidef ∧
      ((Fintype.card V : ℝ) • conditionalHessian p b q r x - conditionalHessianSquare p b q r x).PosSemidef

def IntegralExponentialComparison : Prop :=
  ∀ (h g : ℝ → ℝ) (a b rate : ℝ), a ≤ b → IntervalIntegrable g volume a b →
    (∀ r ∈ Icc a b, h r = h a - ∫ s in a..r, g s) →
    (∀ r ∈ Icc a b, g r ≤ rate * h r) →
    ∀ r ∈ Icc a b, Real.exp (-(rate * (r - a))) * h a ≤ h r

def CellConditionalHessianLower : Prop :=
  GridCovariance → GridKernel → IntegralExponentialComparison →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ q u : ℝ, p.IsCell q u →
    (∀ r ∈ Icc q u, ∀ b x, (conditionalHessian p b q r x).PosSemidef ∧
      ((Fintype.card V : ℝ) • conditionalHessian p b q r x - conditionalHessianSquare p b q r x).PosSemidef) →
    ∀ r ∈ Icc q u, ∀ b x,
      (conditionalHessian p b q r x -
        Real.exp (-(p.variances.2.1 * (Fintype.card V : ℝ) * (r - q))) • p.hessian b q x).PosSemidef

def TraceSquareMonotone : Prop :=
  ∀ (V : Type) [Fintype V] (A B : Matrix V V ℝ), B.PosSemidef → (A - B).PosSemidef →
    Matrix.trace (B * B) ≤ Matrix.trace (A * A)

def HessianSquareJensen : Prop :=
  ∀ (Ω V : Type) [MeasurableSpace Ω] [Fintype V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Matrix V V ℝ), (∀ z, (D z).IsHermitian) →
    (∀ i j, Integrable (fun z ↦ D z i j) μ ∧ Integrable (fun z ↦ (D z i j) ^ 2) μ) →
    let A : Matrix V V ℝ := fun i j ↦ ∫ z, D z i j ∂μ
    Matrix.trace (A * A) ≤ ∫ z, Matrix.trace (D z * D z) ∂μ

def ConditionalTraceSquareLower : Prop :=
  GridKernel → GridCovariance → HessianSquareBound → TraceSquareMonotone → HessianSquareJensen →
  HessianTestBounds →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ q u : ℝ, p.IsCell q u →
    (∀ r ∈ Icc q u, ∀ b x,
      (conditionalHessian p b q r x -
        Real.exp (-(p.variances.2.1 * (Fintype.card V : ℝ) * (r - q))) • p.hessian b q x).PosSemidef) →
    ∀ r ∈ Icc q u, ∀ b x,
      Real.exp (-(2 * (p.variances.2.1 * Fintype.card V) * (r - q))) *
          Matrix.trace (p.hessian b q x * p.hessian b q x) ≤
        p.transition b q r x (fun y ↦ Matrix.trace (p.hessian b r y * p.hessian b r y))

def CellCurvatureLower : Prop :=
  GridKernel → GridCovariance → HessianSquareBound → HessianTestBounds →
  BoundedTransitionTest → InitialHistoryFormula → HistoryLawExpectation → HistoryTower →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ q u : ℝ, p.IsCell q u →
    (∀ r ∈ Icc q u, ∀ b x,
      Real.exp (-(2 * (p.variances.2.1 * Fintype.card V) * (r - q))) *
          Matrix.trace (p.hessian b q x * p.hessian b q x) ≤
        p.transition b q r x (fun y ↦ Matrix.trace (p.hessian b r y * p.hessian b r y))) →
    0 ≤ p.overlapSlope q ∧ ∀ r ∈ Icc q u,
      Real.exp (-(2 * (p.variances.2.1 * Fintype.card V) * (r - q))) * p.overlapSlope q ≤ p.overlapSlope r

def ForwardCurvatureFromArea : Prop :=
  ∀ (S : ℝ → ℝ) (q δ rate : ℝ), 0 < δ → 0 ≤ rate → rate * δ ≤ 1 → 0 ≤ S q →
    ContinuousOn S (Icc q (q + δ)) →
    (∀ r ∈ Icc q (q + δ), Real.exp (-(2 * rate * (r - q))) * S q ≤ S r) →
    (∫ r in q..(q + δ), (q + δ - r) * S r) ≤ δ ^ 2 → S q ≤ 2 * Real.exp 2

def TerminalCurvature : Prop :=
  GridKernel → GridCovariance → HessianSquareBound → HessianTestBounds → InitialHistoryFormula →
  HistoryLawExpectation →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ δ : ℝ, 0 ≤ δ →
    p.variances.2.1 * (Fintype.card V : ℝ) * δ ≤ 1 →
    |p.meanOverlap 1 - 1| ≤ δ / 2 → p.overlapSlope 1 ≤ 1 / 2

end
end SpinGlass.BP.GS
