-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.Statements

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GVD

open GRID0 Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ContDiff ENNReal Topology

noncomputable section

def knots (levels : List ℝ) : Finset (Icc (0 : ℝ) 1) :=
  levels.toFinset.preimage Subtype.val Subtype.val_injective.injOn

def cellSum (levels : List ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ((levels.zip levels.tail).map fun (l, r) ↦ f l r).sum

def historyLaw {V : Type} [Fintype V] (p : Trial V) (q : ℝ) :
    Measure ((Bond V → ℝ) × (V → ℝ)) :=
  (gridDisorderLaw p.variances.1 p.variances.2.2).bind fun disorder ↦
    let b := fun e : Bond V ↦ disorder (.inl e)
    (p.transitionLaw b 0 q (fieldValue disorder)).map (Prod.mk b)

def continuationWeight {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) (σ : Config V) : ℝ :=
  p.continuation b q x (fun τ ↦ if τ = σ then 1 else 0)

def bondObservable {V : Type} (e : Bond V) (σ : Config V) : ℝ :=
  spin σ e.val.out.1 * spin σ e.val.out.2

def bondCurvature {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) (e : Bond V) : ℝ :=
  fieldHessian (fun b' ↦ p.potential b' q x) b e e

def coefficientPotential {V : Type} [Fintype V] (p : Trial V) (q : ℝ) (disorder : Disorder V) : ℝ :=
  p.potential (fun e ↦ disorder (.inl e)) q (fieldValue disorder)

def CoefficientGrowth {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    |f x| ≤ C * (1 + ‖x‖) ∧ (∀ i, |coordinatePartial f x i| ≤ C) ∧
      (∀ i j, |fieldHessian f x i j| ≤ C)

def tiltedHeatValue {V : Type} [Fintype V] (a ρ : ℝ) (f : (V → ℝ) → ℝ) (x : V → ℝ) :
    ℝ :=
  if 0 < a then a⁻¹ * Real.log (gridHeat ρ (fun y ↦ Real.exp (a * f y)) x) else gridHeat ρ f x

def tiltedHeatMean {V : Type} [Fintype V] (a ρ : ℝ) (f : (V → ℝ) → ℝ) (x : V → ℝ)
    (g : (V → ℝ) → ℝ) : ℝ :=
  gridHeat ρ (fun y ↦ Real.exp (a * (f y - tiltedHeatValue a ρ f x)) * g y) x

def heatSource {V : Type} [Fintype V] (a : ℝ) (f : (V → ℝ) → ℝ) (x : V → ℝ) : ℝ :=
  fieldLaplacian f x + a * ∑ i, (coordinatePartial f x i) ^ 2

def rateResponse {V : Type} [Fintype V] (b : Bond V → ℝ) (c : ℝ) (ν : OrderParameter) :
    List ℝ → (V → ℝ) → ℝ
  | l :: r :: rest, x =>
    tiltedGridStep b c ν l r rest x (fun y ↦
      rateResponse b c ν (r :: rest) y +
        (r - l) / 2 * heatSource (cumulative ν l) (finiteGridValue b c ν (r :: rest)) y)
  | _, _ => 0

def auxiliaryResponse {V : Type} [Fintype V] (p : Trial V) (b : Bond V → ℝ)
    (q : ℝ) (x : V → ℝ) : ℝ :=
  rateResponse b p.variances.2.1 p.law (q :: p.tailAt q) x

def varianceDensity {V : Type} [Fintype V] (κ : ℝ) (z : V → ℝ) : ℝ :=
  ((Real.sqrt κ)⁻¹) ^ Fintype.card V *
    Real.exp ((1 - κ⁻¹) * (∑ i, (z i) ^ 2) / 2)

def BondCoefficientsAt {V : Type} [Fintype V] (p : Trial V) : Prop :=
  (∀ q ∈ p.levels, ∀ b x e,
    coordinatePartial (fun b' ↦ p.potential b' q x) b e =
      p.continuation b q x (bondObservable e)) ∧
  (∀ b x e, bondCurvature p b 1 x e = 1 - (p.continuation b 1 x (bondObservable e)) ^ 2) ∧
  ∀ l ∈ p.levels, ∀ r ∈ p.levels, p.IsCell l r → ∀ b x e,
    let a := cumulative p.law l
    let ℓ (q : ℝ) (y : V → ℝ) := p.continuation b q y (bondObservable e)
    bondCurvature p b l x e =
      p.transition b l r x (fun y ↦ bondCurvature p b r y e + a * (ℓ r y) ^ 2) -
        a * (ℓ l x) ^ 2

def AuxiliaryResponseAt {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ q ∈ p.levels,
    Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ auxiliaryResponse p bx.1 q bx.2) ∧
    ∀ b x,
      HasDerivAt (fun c ↦ ({ p with variances := (p.variances.1, c, p.variances.2.2) } :
        Trial V).potential b q x) (auxiliaryResponse p b q x) p.variances.2.1 ∧
      |auxiliaryResponse p b q x| ≤ (Fintype.card V : ℝ) * (Fintype.card V + 1) * (1 - q) / 2

def CoordinatePartialsAt {V : Type} [Fintype V] (p : Trial V) : Prop :=
  (∀ e : Bond V,
    HasDerivWithinAt (fun s ↦ ({ p with variances :=
      (Function.update p.variances.1 e s, p.variances.2) } : Trial V).energy)
      (p.bondSlope (fun e' ↦ if e' = e then 1 else 0)) (Ici 0) (p.variances.1 e)) ∧
  HasDerivWithinAt (fun c ↦ ({ p with variances := (p.variances.1, c, p.variances.2.2) } :
    Trial V).energy) p.auxiliarySlope (Ici 0) p.variances.2.1 ∧
  HasDerivWithinAt (fun γ ↦ ({ p with variances := (p.variances.1, p.variances.2.1, γ) } :
    Trial V).energy) p.fieldSlope (Ici 0) p.variances.2.2

def ContinuousSlopesOn {V : Type} [Fintype V] (p : Trial V) : Prop :=
  ∀ (direction : Variances V),
    ContinuousOn (fun v : Variances V ↦
      let p' := ({ p with variances := v } : Trial V)
      (p'.bondSlope direction.1, p'.auxiliarySlope, p'.fieldSlope)) {v | v.Feasible}

def AtomicGridIntegral : Prop :=
  ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
    ∀ f : Icc (0 : ℝ) 1 → ℝ, Integrable f (ν : Measure _) ∧
      (∫ q, f q ∂(ν : Measure _)) = ∑ q ∈ knots levels, atom ν q * f q

def GridSummationByParts : Prop :=
  AtomicGridIntegral →
  ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
    cumulative ν 0 = (∫ q : Icc (0 : ℝ) 1, if (q : ℝ) = 0 then (1 : ℝ) else 0 ∂(ν : Measure _)) ∧
    ∀ a ∈ levels,
      let tail := levels.dropWhile (· < a)
      (∀ F : ℝ → ℝ, cellSum tail (fun l r ↦ F r - F l) = F 1 - F a) ∧
      (∀ M : ℝ → ℝ,
        cellSum tail (fun l r ↦ cumulative ν l * (M r - M l)) =
          M 1 - cumulative ν a * M a -
            (∫ q : Icc (0 : ℝ) 1, if a < (q : ℝ) then M q else 0 ∂(ν : Measure _))) ∧
      cellSum levels (fun l r ↦ if l < a then r - l else 0) = a

def HistoryExpectations : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ Icc (0 : ℝ) 1,
      IsProbabilityMeasure (historyLaw p q) ∧
      ∀ (f : (Bond V → ℝ) × (V → ℝ) → ℝ), Measurable f →
        (∃ C : ℝ, ∀ bx, |f bx| ≤ C) →
        Integrable f (historyLaw p q) ∧
        p.expectAt q (fun b x ↦ f (b, x)) = ∫ bx, f bx ∂historyLaw p q ∧
        ∀ r ∈ Icc q 1,
          Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
            p.transition bx.1 q r bx.2 (fun y ↦ f (bx.1, y))) ∧
          p.expectAt q (fun b x ↦ p.transition b q r x (fun y ↦ f (b, y))) =
            p.expectAt r (fun b x ↦ f (b, x))

def ContinuationWeights : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ p.levels,
      (∀ σ, Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦
        continuationWeight p bx.1 q bx.2 σ)) ∧
      ∀ b x,
        (∀ σ, 0 ≤ continuationWeight p b q x σ) ∧ (∑ σ, continuationWeight p b q x σ) = 1 ∧
        ∀ f : Config V → ℝ,
          p.continuation b q x f = ∑ σ, continuationWeight p b q x σ * f σ

def ReplicaMoments : Prop :=
  HistoryExpectations → ContinuationWeights → GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ p.levels,
      (∃ μ : Measure (Config V × Config V), IsProbabilityMeasure μ ∧
        ∀ f : Config V → Config V → ℝ,
          Integrable (fun z ↦ f z.1 z.2) μ ∧
          p.replicaAt q f = ∫ z, f z.1 z.2 ∂μ) ∧
      ∀ f : Config V → ℝ,
        p.replicaAt q (fun σ τ ↦ f σ * f τ) =
          p.expectAt q (fun b x ↦ (p.continuation b q x f) ^ 2)

def KernelCoefficientGrowth : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ q ∈ p.levels,
      CoefficientGrowth (coefficientPotential p q) ∧
      (∀ b, CoefficientGrowth (p.potential b q)) ∧
      ∀ e, Continuous (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ bondCurvature p bx.1 q bx.2 e) ∧
        ∃ C : ℝ, ∀ b x, |bondCurvature p b q x e| ≤ C

def GaussianExponentialMoment : Prop :=
  ∀ (I : Type) [Fintype I] (C : ℝ), 0 ≤ C →
    Integrable (fun z : I → ℝ ↦ Real.exp (C * ‖z‖)) (standardGaussianVector I)

def TerminalBondDerivatives : Prop :=
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ b x e,
    coordinatePartial (fun b' ↦ p.potential b' 1 x) b e =
      p.continuation b 1 x (bondObservable e) ∧
    bondCurvature p b 1 x e = 1 - (p.continuation b 1 x (bondObservable e)) ^ 2

def TiltedCoefficientDerivatives : Prop :=
  GaussianExponentialMoment →
  ∀ (V : Type) [Fintype V] (a ρ : ℝ), 0 ≤ a → 0 ≤ ρ →
    ∀ (F : ℝ → (V → ℝ) → ℝ), (∀ s, Continuous (F s)) →
      (∀ y, ContDiff ℝ 2 (fun s ↦ F s y)) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s y,
        |F s y| ≤ C * (1 + |s| + ‖y‖) ∧ |deriv (fun u ↦ F u y) s| ≤ C ∧
          |deriv (fun u ↦ deriv (fun v ↦ F v y) u) s| ≤ C) →
      ∀ s x,
        let step (u : ℝ) := tiltedHeatValue a ρ (F u) x
        let K := tiltedHeatMean a ρ (F s) x
        let d₁ (y : V → ℝ) := deriv (fun u ↦ F u y) s
        let d₂ (y : V → ℝ) := deriv (fun u ↦ deriv (fun v ↦ F v y) u) s
        HasDerivAt step (K d₁) s ∧
        HasDerivAt (fun u ↦ deriv step u) (K (fun y ↦ d₂ y + a * (d₁ y) ^ 2) - a * (K d₁) ^ 2) s

def BondCoefficientPropagation : Prop :=
  GaussianExponentialMoment → TerminalBondDerivatives → TiltedCoefficientDerivatives →
  KernelCoefficientGrowth → GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → BondCoefficientsAt p

def BondCurvatureAverage : Prop :=
  AtomicGridIntegral → GridSummationByParts → HistoryExpectations → ContinuationWeights →
  ReplicaMoments → KernelCoefficientGrowth → GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → BondCoefficientsAt p → ∀ e,
    p.expectAt 0 (fun b x ↦ bondCurvature p b 0 x e) =
      1 - p.replicaAverage (fun _ σ τ ↦
        gridSiteOverlap σ τ e.val.out.1 * gridSiteOverlap σ τ e.val.out.2)

def QuenchedBondHeat : Prop :=
  KernelCoefficientGrowth → GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ e : Bond V,
    HasDerivWithinAt (fun s ↦ ({ p with variances :=
      (Function.update p.variances.1 e s, p.variances.2) } : Trial V).energy)
      (p.expectAt 0 (fun b x ↦ bondCurvature p b 0 x e) / (2 * Fintype.card V))
      (Ici 0) (p.variances.1 e)

def InitialFieldHeat : Prop :=
  KernelCoefficientGrowth → GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    HasDerivWithinAt (fun γ ↦ ({ p with variances := (p.variances.1, p.variances.2.1, γ) } :
      Trial V).energy) (p.meanHessianTrace 0 / 2) (Ici 0) p.variances.2.2

def PositiveVarianceDensity : Prop :=
  ∀ (V : Type) [Fintype V] (κ : ℝ), 0 < κ →
    (standardGaussianVector V).map (fun z i ↦ Real.sqrt κ * z i) =
      (standardGaussianVector V).withDensity (fun z ↦ ENNReal.ofReal (varianceDensity κ z))

def MovingGaussianAverage : Prop :=
  GaussianExponentialMoment → PositiveVarianceDensity →
  ∀ (V : Type) [Fintype V] (c Δ : ℝ), 0 < c → 0 < Δ →
    ∀ (F R : ℝ → (V → ℝ) → ℝ),
      let near := Ioo (c / 2) (2 * c)
      (∀ u ∈ near, Measurable (F u)) → Measurable (R c) →
      (∃ C : ℝ, 0 ≤ C ∧ (∀ y, |F c y| ≤ C * Real.exp (C * ‖y‖)) ∧
        ∀ u ∈ near, ∀ y, HasDerivAt (fun v ↦ F v y) (R u y) u ∧
          |R u y| ≤ C * Real.exp (C * ‖y‖)) →
      ∀ x,
        (∀ u ∈ near, Integrable (fun z ↦ F u (fun i ↦ x i + Real.sqrt (u * Δ) * z i))
            (standardGaussianVector V) ∧
          Integrable (fun z ↦ F c (fun i ↦ x i + Real.sqrt (u * Δ) * z i))
            (standardGaussianVector V)) ∧
        Integrable (fun z ↦ R c (fun i ↦ x i + Real.sqrt (c * Δ) * z i)) (standardGaussianVector V) ∧
        HasDerivAt (fun u ↦ gridHeat (u * Δ) (F u) x - gridHeat (u * Δ) (F c) x)
          (gridHeat (c * Δ) (R c) x) c

def TiltedMovingHeat : Prop :=
  GaussianExponentialMoment → PositiveVarianceDensity → MovingGaussianAverage → GridKernel →
  ∀ (V : Type) [Fintype V] (a Δ : ℝ), 0 ≤ a → 0 < Δ →
    ∀ (F R : ℝ → (V → ℝ) → ℝ), (∀ u > 0, CoefficientGrowth (F u)) →
      (∀ u > 0, Measurable (R u)) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u > 0, ∀ y,
        HasDerivAt (fun v ↦ F v y) (R u y) u ∧ |R u y| ≤ C) →
      ∀ c > 0, ∀ x,
        HasDerivAt (fun u ↦ tiltedHeatValue a (u * Δ) (F u) x)
          (tiltedHeatMean a (c * Δ) (F c) x (fun y ↦ R c y + Δ / 2 * heatSource a (F c) y)) c

def AuxiliarySourceBound : Prop :=
  KernelCoefficientGrowth → GridKernel → GridCovariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ q ∈ p.levels, ∀ a ∈ Icc (0 : ℝ) 1,
    Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ heatSource a (p.potential bx.1 q) bx.2) ∧
    ∀ b x, |heatSource a (p.potential b q) x| ≤ (Fintype.card V : ℝ) * (Fintype.card V + 1)

def AuxiliaryResponseDerivative : Prop :=
  GaussianExponentialMoment → PositiveVarianceDensity → MovingGaussianAverage → TiltedMovingHeat →
  KernelCoefficientGrowth → HistoryExpectations → AuxiliarySourceBound → GridKernel → GridCovariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    0 < p.variances.2.1 → AuxiliaryResponseAt p

def QuenchedAuxiliaryHeat : Prop :=
  GridKernel →
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → 0 < p.variances.2.1 → AuxiliaryResponseAt p) →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → 0 < p.variances.2.1 →
    HasDerivAt (fun c ↦ ({ p with variances := (p.variances.1, c, p.variances.2.2) } :
      Trial V).energy)
      (p.expectAt 0 (fun b x ↦ auxiliaryResponse p b 0 x) / Fintype.card V -
        (∫ q in (0 : ℝ)..1, q * cumulative p.law q) / 2) p.variances.2.1

def AuxiliaryResponseSum : Prop :=
  HistoryExpectations → KernelCoefficientGrowth → AuxiliarySourceBound → GridKernel → GridCovariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → AuxiliaryResponseAt p →
    p.expectAt 0 (fun b x ↦ auxiliaryResponse p b 0 x) / Fintype.card V =
      cellSum p.levels (fun l r ↦ (r - l) * (p.meanHessianTrace r + cumulative p.law l * p.meanOverlap r)) / 2

def TraceJumpIdentity : Prop :=
  AtomicGridIntegral → GridSummationByParts → GridKernel → GridCovariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    (∀ l ∈ p.levels, ∀ r ∈ p.levels, p.IsCell l r →
      p.meanHessianTrace l + cumulative p.law l * p.meanOverlap l =
        p.meanHessianTrace r + cumulative p.law l * p.meanOverlap r) ∧
    ∀ a ∈ p.levels,
      p.meanHessianTrace a + cumulative p.law a * p.meanOverlap a =
        1 - (∫ q : Icc (0 : ℝ) 1, if a < (q : ℝ) then p.meanOverlap q else 0 ∂(p.law : Measure _))

def TraceMomentReduction : Prop :=
  AtomicGridIntegral → GridSummationByParts → TraceJumpIdentity → GridKernel → GridCovariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    cellSum p.levels (fun l r ↦ (r - l) * (p.meanHessianTrace r + cumulative p.law l * p.meanOverlap r)) / 2 -
      (∫ q in (0 : ℝ)..1, q * cumulative p.law q) / 2 = p.auxiliarySlope ∧
    p.fieldSlope = p.meanHessianTrace 0 / 2

def GridSlopesContinuous : Prop :=
  AtomicGridIntegral → GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ContinuousSlopesOn p

def ClosedAuxiliaryDerivative : Prop :=
  AtomicGridIntegral → GridSlopesContinuous → GridKernel →
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → 0 < p.variances.2.1 →
    HasDerivAt (fun c ↦ ({ p with variances := (p.variances.1, c, p.variances.2.2) } :
      Trial V).energy) p.auxiliarySlope p.variances.2.1) →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    HasDerivWithinAt (fun c ↦ ({ p with variances := (p.variances.1, c, p.variances.2.2) } :
      Trial V).energy) p.auxiliarySlope (Ici 0) p.variances.2.1

def AffineTrialChainRule : Prop :=
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → CoordinatePartialsAt p) →
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ContinuousSlopesOn p) →
  ∀ (V : Type) [Fintype V], 1 ≤ Fintype.card V →
    ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
    ∀ (base direction : Variances V) (a b : ℝ), a < b →
      (∀ s ∈ Icc a b, (base + s • direction).Feasible) →
      ∀ s ∈ Icc a b,
        let p (u : ℝ) := Trial.mk (base + u • direction) ν levels
        HasDerivWithinAt (fun u ↦ (p u).energy)
          ((p s).bondSlope direction.1 + direction.2.1 * (p s).auxiliarySlope +
            direction.2.2 * (p s).fieldSlope) (Icc a b) s

def GridSlopeBounds : Prop :=
  AtomicGridIntegral → HistoryExpectations → ContinuationWeights → ReplicaMoments → GridKernel → GridCovariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid → ∀ d : Bond V → ℝ,
    |p.bondSlope d| ≤ (∑ e, |d e|) / (2 * Fintype.card V) ∧
    |p.auxiliarySlope| ≤ 1 / 2 ∧ |p.fieldSlope| ≤ 1 / 2

def ProfileSlopeExpansion : Prop :=
  AtomicGridIntegral → HistoryExpectations → ContinuationWeights → ReplicaMoments → GridKernel →
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (p : Trial V), p.Valid →
    ∀ (S : V → ℝ), S 0 = 0 → (∀ z, S (-z) = S z) → ∀ scale : ℝ,
      p.bondSlope (gridBondProfile S scale) =
        scale * (∑ z, S z) * p.auxiliarySlope - (scale / 4) * p.replicaAverage (gridShiftedQuadratic S)

def TotalPathSlopeBound : Prop :=
  AtomicGridIntegral → HistoryExpectations → ContinuationWeights → ReplicaMoments → GridKernel →
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (p : Trial V), p.Valid →
    ∀ (B : V → ℝ), IsKernel B → |-(1 / 4) * p.replicaAverage (gridShiftedQuadratic B)| ≤ 1

def ZeroAuxiliaryEndpoint : Prop :=
  ∀ (V : Type) [Fintype V] [AddCommGroup V] (B : V → ℝ) (t γ : ℝ)
    (ν : OrderParameter) (levels : List ℝ),
    finiteGridTrial (gridBondProfile B t) 0 γ ν levels = finitePressure B t γ

def ZeroBondFactorization : Prop :=
  ∀ (V : Type) [Fintype V] (c : ℝ), 0 ≤ c →
    ∀ (ν : OrderParameter) (levels : List ℝ) (x : V → ℝ),
      finiteGridValue (V := V) (fun _ ↦ 0) c ν levels x =
        ∑ i, gridValue c ν levels (x i)

def ZeroBondEndpoint : Prop :=
  ZeroBondFactorization →
  ∀ (V : Type) [Fintype V], 1 ≤ Fintype.card V → ∀ c γ : ℝ, 0 ≤ c → 0 ≤ γ →
    ∀ (ν : OrderParameter) (levels : List ℝ),
      finiteGridTrial (V := V) (fun _ ↦ 0) c γ ν levels = gridFunctional c γ ν levels

end
end SpinGlass.BP.GVD
