-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GC

open GRID0 MeasureTheory Set
open scoped BigOperators Classical ContDiff

noncomputable section

def spatialPartial {V : Type} : List V → ((V → ℝ) → ℝ) → (V → ℝ) → ℝ
  | [], f => f
  | i :: is, f => fun x ↦ coordinatePartial (spatialPartial is f) x i

def timePartial {V : Type} (l u : ℝ) (f : ℝ → (V → ℝ) → ℝ)
    (r : ℝ) (x : V → ℝ) : ℝ :=
  derivWithin (fun s ↦ f s x) (Icc l u) r

def conditionalHessianSquare {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) (i j : V) (s : ℝ) : ℝ :=
  p.transition b q s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i j)

def initialExpectation {V : Type} [Fintype V] (p : Trial V)
    (f : (Bond V → ℝ) → (V → ℝ) → ℝ) : ℝ :=
  ∫ disorder : Disorder V, f (fun e ↦ disorder (.inl e)) (fieldValue disorder)
    ∂gridDisorderLaw p.variances.1 p.variances.2.2

def continuationWeight {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) (σ : Config V) : ℝ :=
  p.continuation b q x (fun τ ↦ if τ = σ then 1 else 0)

structure ContinuationFacts {V : Type} [Fintype V] (p : Trial V) : Prop where
  measurable : ∀ q ∈ Icc (0 : ℝ) 1, ∀ f : Config V → ℝ,
    Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.continuation bx.1 q bx.2 f)
  nonneg : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x σ, 0 ≤ continuationWeight p b q x σ
  sum_one : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, (∑ σ, continuationWeight p b q x σ) = 1
  expectation : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x (f : Config V → ℝ),
    p.continuation b q x f = ∑ σ, continuationWeight p b q x σ * f σ

structure CellPotentialFacts {V : Type} [Fintype V] (p : Trial V) (l u : ℝ) : Prop where
  smooth : ∀ b, ContDiffOn ℝ ∞ (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ)
  bounded : ∀ n : ℕ, 0 < n → ∃ B : ℝ, ∀ b (z : ℝ × (V → ℝ)), z ∈ Icc l u ×ˢ univ →
    ‖iteratedFDerivWithin ℝ n (Function.uncurry (p.potential b)) (Icc l u ×ˢ univ) z‖ ≤ B

abbrev SpatialTestsOnCells {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ l u, p.IsCell l u → ∀ b (is : List V), is ≠ [] →
    let f (r : ℝ) := spatialPartial is (p.potential b r)
    IsTransitionTest l u f (timePartial l u f)

abbrev MagnetizationGeneratorOnCells {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ l u, p.IsCell l u → ∀ b i,
    let f (r : ℝ) (x : V → ℝ) := p.magnetization b r x i
    ∀ r ∈ Icc l u, ∀ x, p.generator b (cumulative p.law l) f (timePartial l u f) r x = 0

abbrev HessianGeneratorOnCells {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ l u, p.IsCell l u → ∀ b i j,
    let f (r : ℝ) (x : V → ℝ) := p.hessian b r x i j
    ∀ r ∈ Icc l u, ∀ x,
      p.generator b (cumulative p.law l) f (timePartial l u f) r x =
        -(p.variances.2.1 * cumulative p.law l) * (p.hessian b r x * p.hessian b r x) i j

abbrev BoundedSymmetricHessian {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∃ B : ℝ, ∀ r ∈ Icc (0 : ℝ) 1, ∀ b x,
    (p.hessian b r x).IsHermitian ∧ ∀ i j, |p.hessian b r x i j| ≤ B

abbrev ConditionalSquareRegularity {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x i j,
    let A := conditionalHessianSquare p b q x i j
    ContinuousOn A (Icc q 1) ∧ ∀ r ∈ Icc q 1,
      IntervalIntegrable A volume q r ∧
      IntervalIntegrable (fun s ↦ cumulative p.law s * A s) volume q r

abbrev ConditionalMomentFormulas {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, ∀ r ∈ Icc q 1, ∀ i j,
    let A := conditionalHessianSquare p b q x i j
    let c := p.variances.2.1
    p.transition b q r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y j) -
        p.magnetization b q x i * p.magnetization b q x j = c * (∫ s in q..r, A s) ∧
    p.hessian b q x i j = p.transition b q r x (fun y ↦ p.hessian b r y i j) +
      c * (∫ s in q..r, cumulative p.law s * A s)

structure SpinCovarianceFacts {V : Type} [Fintype V] (p : Trial V) : Prop where
  measurable : ∀ q ∈ Icc (0 : ℝ) 1, ∀ i j,
    Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.covariance bx.1 q bx.2 i j)
  posSemidef : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, (p.covariance b q x).PosSemidef
  le_card : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x,
    ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - p.covariance b q x).PosSemidef
  bounded : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x i j, |p.covariance b q x i j| ≤ 2
  trace : ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x,
    Matrix.trace (p.covariance b q x) =
      Fintype.card V - ∑ i, (p.continuation b q x (fun σ ↦ spin σ i)) ^ 2

def GridCellInduction : Prop :=
  ∀ (V : Type) (p : Trial V) (P : ℝ → ℝ → Prop),
    (∀ q ∈ Icc (0 : ℝ) 1, P q q) →
    (∀ l u, p.IsCell l u → P l u) →
    (∀ l s u : ℝ, l ∈ Icc (0 : ℝ) 1 → s ∈ Icc l 1 → u ∈ Icc s 1 →
      P l s → P s u → P l u) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, P q r

def CumulativeOnCells : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    Monotone (cumulative p.law) ∧
    (∀ s : ℝ, cumulative p.law s ∈ Icc (0 : ℝ) 1) ∧
    (∀ l u, p.IsCell l u → ∀ s ∈ Ico l u, cumulative p.law s = cumulative p.law l)

def KernelAction : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      (∀ (f : (Bond V → ℝ) → (V → ℝ) → ℝ) (B : ℝ),
        Measurable (Function.uncurry f) → (∀ b y, |f b y| ≤ B) →
        Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transition bx.1 q r bx.2 (f bx.1)) ∧
        ∀ b x, |p.transition b q r x (f b)| ≤ B) ∧
      (∀ s ∈ Icc r 1, ∀ b x (f : (V → ℝ) → ℝ), Measurable f →
        (∃ B : ℝ, ∀ y, |f y| ≤ B) →
        p.transition b q s x f = p.transition b q r x (fun y ↦ p.transition b r s y f)) ∧
      (q = r → ∀ b x f, p.transition b q r x f = f x)

def TerminalDerivatives : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ b x,
    (∀ i, p.magnetization b 1 x i = p.continuation b 1 x (fun σ ↦ spin σ i)) ∧
    p.hessian b 1 x = p.covariance b 1 x

def ContinuationThroughTerminal : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x (f : Config V → ℝ),
      p.continuation b q x f =
        p.transition b q 1 x (fun y ↦ finiteGibbsMean (Sum.elim b y) f)

def ContinuationWeights : Prop :=
  GridKernel → KernelAction → ContinuationThroughTerminal →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ContinuationFacts p

def CellPotentialSlice : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ l u, p.IsCell l u → CellPotentialFacts p l u

def StripSpatialJets : Prop :=
  ∀ (V : Type) [Fintype V] (l u : ℝ) (U : ℝ → (V → ℝ) → ℝ), l < u →
    let S : Set (ℝ × (V → ℝ)) := Icc l u ×ˢ univ
    ContDiffOn ℝ ∞ (Function.uncurry U) S →
    ∀ is : List V,
      let f (r : ℝ) := spatialPartial is (U r)
      let v (j : Fin is.length) : ℝ × (V → ℝ) := (0, Pi.single (is.get j) 1)
      ContDiffOn ℝ ∞ (Function.uncurry f) S ∧
      ∀ r ∈ Icc l u, ∀ x,
        f r x = iteratedFDerivWithin ℝ is.length (Function.uncurry U) S (r, x) v

def StripTimeJets : Prop :=
  StripSpatialJets →
  ∀ (V : Type) [Fintype V] (l u : ℝ) (U : ℝ → (V → ℝ) → ℝ), l < u →
    let S : Set (ℝ × (V → ℝ)) := Icc l u ×ˢ univ
    ContDiffOn ℝ ∞ (Function.uncurry U) S →
    ∀ is : List V, ∀ r ∈ Icc l u, ∀ x,
      let f (s : ℝ) := spatialPartial is (U s)
      let v (j : Fin is.length) : ℝ × (V → ℝ) := (0, Pi.single (is.get j) 1)
      HasDerivWithinAt (fun s ↦ f s x)
        (iteratedFDerivWithin ℝ (is.length + 1) (Function.uncurry U) S (r, x)
          (Fin.cons (1, 0) v)) (Icc l u) r

def StripPartialCommutation : Prop :=
  StripSpatialJets → StripTimeJets →
  ∀ (V : Type) [Fintype V] (l u : ℝ) (U : ℝ → (V → ℝ) → ℝ), l < u →
    ContDiffOn ℝ ∞ (Function.uncurry U) (Icc l u ×ˢ univ) →
    ∀ r ∈ Icc l u, ∀ x i j,
      fieldHessian (U r) x i j = fieldHessian (U r) x j i ∧
      timePartial l u (fun s y ↦ coordinatePartial (U s) y i) r x =
        coordinatePartial (timePartial l u U r) x i

def CellSpatialTests : Prop :=
  StripSpatialJets → StripTimeJets →
  ∀ (V : Type) [Fintype V] (p : Trial V),
    (∀ l u, p.IsCell l u → CellPotentialFacts p l u) → SpatialTestsOnCells p

def TransitionProductRule : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V) (b : Bond V → ℝ) (l u a : ℝ)
    (f g df dg : ℝ → (V → ℝ) → ℝ),
    IsTransitionTest l u f df → IsTransitionTest l u g dg →
    let fg (r : ℝ) (x : V → ℝ) := f r x * g r x
    let dfg (r : ℝ) (x : V → ℝ) := df r x * g r x + f r x * dg r x
    IsTransitionTest l u fg dfg ∧
    ∀ r ∈ Icc l u, ∀ x,
      p.generator b a fg dfg r x =
        f r x * p.generator b a g dg r x + g r x * p.generator b a f df r x +
        p.variances.2.1 * ∑ i, coordinatePartial (f r) x i * coordinatePartial (g r) x i

def MagnetizationGenerator : Prop :=
  GridKernel → StripSpatialJets → StripTimeJets → StripPartialCommutation →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    (∀ l u, p.IsCell l u → CellPotentialFacts p l u) → MagnetizationGeneratorOnCells p

def HessianGenerator : Prop :=
  StripSpatialJets → StripTimeJets → StripPartialCommutation →
  ∀ (V : Type) [Fintype V] (p : Trial V),
    (∀ l u, p.IsCell l u → CellPotentialFacts p l u) →
    MagnetizationGeneratorOnCells p → HessianGeneratorOnCells p

def HessianGeometry : Prop :=
  GridCellInduction → StripSpatialJets → StripTimeJets → StripPartialCommutation →
  ∀ (V : Type) [Fintype V] (p : Trial V),
    (∀ l u, p.IsCell l u → CellPotentialFacts p l u) → BoundedSymmetricHessian p

def ConditionalHessianSquare : Prop :=
  GridKernel → GridCellInduction → CumulativeOnCells → TransitionProductRule →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → SpatialTestsOnCells p → ConditionalSquareRegularity p

def IntegrateAcrossCells : Prop :=
  GridCellInduction →
  ∀ (V : Type) (p : Trial V), ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
    ∀ (F f : ℝ → ℝ) (g : ℝ → ℝ → ℝ), IntervalIntegrable f volume q r →
      (∀ l u, p.IsCell l u → q ≤ l → u ≤ r →
        (∀ s ∈ Icc l u, HasDerivWithinAt F (g l s) (Icc l u) s) ∧
        (∀ᵐ s ∂volume.restrict (Ioc l u), f s = g l s)) →
      F r - F q = ∫ s in q..r, f s

def MagnetizationMartingale : Prop :=
  GridKernel → KernelAction → GridCellInduction → IntegrateAcrossCells →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → SpatialTestsOnCells p → MagnetizationGeneratorOnCells p →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, ∀ r ∈ Icc q 1, ∀ i,
      p.transition b q r x (fun y ↦ p.magnetization b r y i) = p.magnetization b q x i

def ConditionalMatrixIncrements : Prop :=
  GridKernel → KernelAction → CumulativeOnCells → TransitionProductRule →
  GridCellInduction → IntegrateAcrossCells →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    SpatialTestsOnCells p → MagnetizationGeneratorOnCells p → HessianGeneratorOnCells p →
    BoundedSymmetricHessian p → ConditionalSquareRegularity p → ConditionalMomentFormulas p

def SpinCovariance : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), ContinuationFacts p → SpinCovarianceFacts p

def CovarianceIncrement : Prop :=
  GridKernel → KernelAction → ContinuationThroughTerminal →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → SpinCovarianceFacts p →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ b y i, p.magnetization b s y i = p.continuation b s y (fun σ ↦ spin σ i)) →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, ∀ r ∈ Icc q 1, ∀ i j,
      let A := conditionalHessianSquare p b q x i j
      let c := p.variances.2.1
      (p.transition b q r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y j) -
        p.magnetization b q x i * p.magnetization b q x j = c * (∫ s in q..r, A s)) →
      p.covariance b q x i j =
        p.transition b q r x (fun y ↦ p.covariance b r y i j) + c * (∫ s in q..r, A s)

def ConditionalMatrixPositivity : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → BoundedSymmetricHessian p → SpinCovarianceFacts p →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x,
    (Matrix.of fun i j ↦ p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j)).PosSemidef ∧
    ∀ s ∈ Icc q 1, (Matrix.of fun i j ↦ conditionalHessianSquare p b q x i j s).PosSemidef

def HessianCovarianceOrder : Prop :=
  CumulativeOnCells →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → SpinCovarianceFacts p →
    ∀ q ∈ Icc (0 : ℝ) 1, ∀ b x,
    let a := cumulative p.law
    let A (i j : V) := conditionalHessianSquare p b q x i j
    let c := p.variances.2.1
    let C := p.covariance b q x
    let D := p.hessian b q x
    (Matrix.of fun i j ↦ p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j)).PosSemidef →
    (∀ s ∈ Icc q 1, (Matrix.of fun i j ↦ A i j s).PosSemidef) →
    (∀ i j,
      let T := p.transition b q 1 x (fun y ↦ p.covariance b 1 y i j)
      IntervalIntegrable (A i j) volume q 1 ∧
      IntervalIntegrable (fun s ↦ a s * A i j s) volume q 1 ∧
      C i j = T + c * (∫ s in q..1, A i j s) ∧
      D i j = T + c * (∫ s in q..1, a s * A i j s)) →
    (a q • C).PosSemidef ∧ (D - a q • C).PosSemidef ∧ (C - D).PosSemidef

def HistoryExpectation : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ q ∈ Icc (0 : ℝ) 1,
    ∀ f : (Bond V → ℝ) → (V → ℝ) → ℝ,
      p.expectAt q f = initialExpectation p (fun b x ↦ p.transition b 0 q x (f b))

def ReplicaOverlap : Prop :=
  GridKernel → KernelAction → HistoryExpectation →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ContinuationFacts p →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ b y i, p.magnetization b s y i = p.continuation b s y (fun σ ↦ spin σ i)) →
    ∀ q ∈ Icc (0 : ℝ) 1,
      p.meanOverlap q = p.expectAt q (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) /
        Fintype.card V ∧ p.meanOverlap q ∈ Icc (0 : ℝ) 1

def AveragedHessianSquare : Prop :=
  GridKernel → KernelAction → HistoryExpectation →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → BoundedSymmetricHessian p → ConditionalSquareRegularity p →
    ContinuousOn p.overlapSlope (Icc (0 : ℝ) 1) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ p.overlapSlope r

def InitialExpectationIntegral : Prop :=
  GridKernel → KernelAction → HistoryExpectation →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ (f : ℝ → (Bond V → ℝ) → (V → ℝ) → ℝ) (a : ℝ → ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, Measurable (Function.uncurry (f s))) →
      (∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b y, |f s b y| ≤ B) →
      (∀ b x, ContinuousOn (fun s ↦ p.transition b 0 s x (f s b)) (Icc (0 : ℝ) 1)) →
      Measurable a → (∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |a s| ≤ B) →
      ∀ r ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun s ↦ a s * p.expectAt s (f s)) volume 0 r ∧
        (∫ s in (0 : ℝ)..r, a s * p.expectAt s (f s)) =
          initialExpectation p (fun b x ↦ ∫ s in (0 : ℝ)..r, a s * p.transition b 0 s x (f s b))

def TraceIncrements : Prop :=
  GridKernel → KernelAction → CumulativeOnCells → HistoryExpectation → InitialExpectationIntegral →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    BoundedSymmetricHessian p → ConditionalSquareRegularity p → ConditionalMomentFormulas p →
    (∀ q ∈ Icc (0 : ℝ) 1,
      p.meanOverlap q = p.expectAt q (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) / Fintype.card V) →
    IntervalIntegrable p.overlapSlope volume 0 1 ∧
    IntervalIntegrable (fun s ↦ cumulative p.law s * p.overlapSlope s) volume 0 1 ∧
    ∀ r ∈ Icc (0 : ℝ) 1,
      p.meanOverlap r - p.meanOverlap 0 = ∫ s in (0 : ℝ)..r, p.overlapSlope s ∧
      p.meanHessianTrace r - p.meanHessianTrace 0 =
        -(∫ s in (0 : ℝ)..r, cumulative p.law s * p.overlapSlope s)

def TraceRegularity : Prop :=
  CumulativeOnCells →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ContinuousOn p.overlapSlope (Icc (0 : ℝ) 1) →
    (∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ p.overlapSlope r) →
    IntervalIntegrable p.overlapSlope volume 0 1 →
    IntervalIntegrable (fun s ↦ cumulative p.law s * p.overlapSlope s) volume 0 1 →
    (∀ r ∈ Icc (0 : ℝ) 1,
      p.meanOverlap r - p.meanOverlap 0 = ∫ s in (0 : ℝ)..r, p.overlapSlope s ∧
      p.meanHessianTrace r - p.meanHessianTrace 0 =
        -(∫ s in (0 : ℝ)..r, cumulative p.law s * p.overlapSlope s)) →
    MonotoneOn p.meanOverlap (Icc (0 : ℝ) 1) ∧
    AbsolutelyContinuousOnInterval p.meanOverlap 0 1 ∧
    AbsolutelyContinuousOnInterval p.meanHessianTrace 0 1 ∧
    (∀ l u, p.IsCell l u → ∀ r ∈ Icc l u,
      HasDerivWithinAt p.meanOverlap (p.overlapSlope r) (Icc l u) r ∧
      HasDerivWithinAt p.meanHessianTrace (-(cumulative p.law l) * p.overlapSlope r) (Icc l u) r)

def TerminalTrace : Prop :=
  GridKernel → KernelAction → HistoryExpectation → TerminalDerivatives →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → SpinCovarianceFacts p →
    p.meanOverlap 1 = p.expectAt 1 (fun b x ↦ ∑ i, (p.magnetization b 1 x i) ^ 2) / Fintype.card V →
    p.meanHessianTrace 1 = 1 - p.meanOverlap 1

end

end SpinGlass.BP.GC
