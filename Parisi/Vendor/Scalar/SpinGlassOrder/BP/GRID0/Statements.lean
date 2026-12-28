-- Modified for this formalization. See THIRD_PARTY_NOTICES.md.
module

/- SPDX-License-Identifier: Apache-2.0 -/

public import Parisi.Vendor.Scalar.SpinGlassOrder.BP.GRID0.GridData
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.Probability.Moments.Variance

@[expose] public section

set_option autoImplicit false

namespace SpinGlass.BP.GRID0

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ContDiff NNReal Topology

noncomputable section

def GridKernel : Prop :=
  GridStepNormalization ∧
  (∀ (V : Type) [Fintype V] (f : (V → ℝ) → ℝ), ContDiff ℝ 2 f →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * Real.exp (C * ‖x‖) ∧
      (∀ i, |coordinatePartial f x i| ≤ C * Real.exp (C * ‖x‖)) ∧
      (∀ i j, |fieldHessian f x i j| ≤ C * Real.exp (C * ‖x‖))) →
    ∀ (x : V → ℝ) (ρ : ℝ), 0 ≤ ρ →
      Integrable (fun z ↦ f (fun i ↦ x i + Real.sqrt ρ * z i)) (standardGaussianVector V) ∧
      Integrable (fun z ↦ fieldLaplacian f (fun i ↦ x i + Real.sqrt ρ * z i))
        (standardGaussianVector V) ∧
      HasDerivWithinAt (fun v ↦ gridHeat v f x) (gridHeat ρ (fieldLaplacian f) x / 2) (Ici 0) ρ) ∧
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →

    (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      Measurable (fun bx : (Bond V → ℝ) × (V → ℝ) ↦ p.transitionLaw bx.1 q r bx.2) ∧
      ∀ b x, IsProbabilityMeasure (p.transitionLaw b q r x) ∧
        ∀ f : (V → ℝ) → ℝ, Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
          Integrable f (p.transitionLaw b q r x) ∧
          p.transition b q r x f = ∫ y, f y ∂p.transitionLaw b q r x) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ s ∈ Icc r 1, ∀ b x,
      (p.transitionLaw b q r x).bind (p.transitionLaw b r s) = p.transitionLaw b q s x) ∧

    (∀ times : List ℝ, (∀ q ∈ times, q ∈ Icc (0 : ℝ) 1) → (p.refine times).Valid) ∧
    (∀ levels : List ℝ, IsTrialGrid p.law levels → (∀ q ∈ p.levels, q ∈ levels) →
      let p' := { p with levels := levels }
      p'.energy = p.energy ∧
      (∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, p'.potential b q x = p.potential b q x) ∧
      (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1, ∀ b x,
        p'.transitionLaw b q r x = p.transitionLaw b q r x) ∧
      (∀ times : List ℝ, (∀ q ∈ times, q ∈ p.levels) →
        p'.observationLaw times = p.observationLaw times)) ∧
    IsProbabilityMeasure p.pathLaw ∧
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc q 1,
      ∀ f : ((Bond V → ℝ) × (V → ℝ) × (V → ℝ) × Config V) → ℝ,
        Measurable f → (∃ C : ℝ, ∀ y, |f y| ≤ C) →
        let p' := p.refine [q, r]
        (∫ zσ, f (p'.rawBonds zσ.1, p'.rawField zσ.1 q, p'.rawField zσ.1 r, zσ.2) ∂p'.pathLaw) =
          p.expectAt q (fun b x ↦ p.transition b q r x
            (fun y ↦ p.continuation b r y (fun σ ↦ f (b, x, y, σ))))) ∧

    (∀ η : OrderParameter, IsTrialGrid η p.levels → ∀ l u : ℝ, p.IsCell l u →
      let U (z : ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) :=
        ({ p with law := mix p.law η z.2.1 } : Trial V).potential z.2.2.1 z.1 z.2.2.2
      let domain : Set (ℝ × ℝ × ((Bond V → ℝ) × (V → ℝ))) :=
        Icc l u ×ˢ (Icc 0 1 ×ˢ univ)
      ContDiffOn ℝ ∞ U domain ∧
      ∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ z ∈ domain, ‖iteratedFDerivWithin ℝ n U domain z‖ ≤ C) ∧
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ b x, ∀ i, |p.magnetization b q x i| ≤ 1) ∧
    ContinuousOn (fun z : ℝ × ((Bond V → ℝ) × (V → ℝ)) ↦
      (p.potential z.2.1 z.1 z.2.2, p.magnetization z.2.1 z.1 z.2.2,
        p.hessian z.2.1 z.1 z.2.2)) (Icc 0 1 ×ˢ univ) ∧
    (∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u, ∀ b x,
      HasDerivWithinAt (fun v ↦ p.potential b v x)
        (-(p.variances.2.1 / 2) * (fieldLaplacian (p.potential b r) x +
          cumulative p.law l * ∑ i, (p.magnetization b r x i) ^ 2)) (Icc l u) r) ∧
    (∀ l u : ℝ, p.IsCell l u → ∀ q ∈ Ico (0 : ℝ) u, ∀ r ∈ Icc (max q l) u,
      ∀ (f dt : ℝ → (V → ℝ) → ℝ), IsTransitionTest l u f dt → ∀ b x,
        HasDerivWithinAt (fun v ↦ p.transition b q v x (f v))
          (p.transition b q r x (p.generator b (cumulative p.law l) f dt r))
          (Icc (max q l) u) r) ∧
    (∀ q ∈ Icc (0 : ℝ) 1,
      Integrable (fun disorder : Disorder V ↦ p.potential (fun e ↦ disorder (.inl e)) q (fieldValue disorder))
        (gridDisorderLaw p.variances.1 p.variances.2.2)) ∧
    ContinuousOn (fun v : Variances V ↦ ({ p with variances := v } : Trial V).energy)
      {v | v.Feasible} ∧
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ f : Variances V → Config V → Config V → ℝ,
      (∀ σ τ, ContinuousOn (fun v ↦ f v σ τ) {v | v.Feasible}) →
      ContinuousOn (fun v : Variances V ↦ ({ p with variances := v } : Trial V).replicaAt q (f v))
        {v | v.Feasible})

def GridCovariance : Prop :=
  GridKernel →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    (∀ q ∈ Icc (0 : ℝ) 1, ∀ b x,
      let m := p.magnetization b q x
      let D := p.hessian b q x
      let C := p.covariance b q x
      (∀ i, m i = p.continuation b q x (fun σ ↦ spin σ i)) ∧
      (q = 1 → D = C) ∧
      Matrix.PosSemidef (cumulative p.law q • C) ∧
      Matrix.PosSemidef (D - cumulative p.law q • C) ∧
      Matrix.PosSemidef (C - D) ∧ Matrix.PosSemidef ((Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - C) ∧
      ∀ r ∈ Icc q 1, ∀ i j,
        let A (s : ℝ) := p.transition b q s x (fun y ↦ (p.hessian b s y * p.hessian b s y) i j)
        let c := p.variances.2.1
        IntervalIntegrable A volume q r ∧
        IntervalIntegrable (fun s ↦ cumulative p.law s * A s) volume q r ∧
        p.transition b q r x (fun y ↦ p.magnetization b r y i) = m i ∧
        p.transition b q r x (fun y ↦ p.magnetization b r y i * p.magnetization b r y j) -
            m i * m j = c * (∫ s in q..r, A s) ∧
        D i j = p.transition b q r x (fun y ↦ p.hessian b r y i j) +
            c * (∫ s in q..r, cumulative p.law s * A s) ∧
        C i j = p.transition b q r x (fun y ↦ p.covariance b r y i j) + c * (∫ s in q..r, A s)) ∧
    (∀ q ∈ Icc (0 : ℝ) 1,
      p.meanOverlap q = p.expectAt q (fun b x ↦ ∑ i, (p.magnetization b q x i) ^ 2) /
        Fintype.card V ∧ p.meanOverlap q ∈ Icc (0 : ℝ) 1) ∧
    ContinuousOn p.overlapSlope (Icc 0 1) ∧
    MonotoneOn p.meanOverlap (Icc 0 1) ∧
    AbsolutelyContinuousOnInterval p.meanOverlap 0 1 ∧
    AbsolutelyContinuousOnInterval p.meanHessianTrace 0 1 ∧
    (∀ l u : ℝ, p.IsCell l u → ∀ r ∈ Icc l u,
      HasDerivWithinAt p.meanOverlap (p.overlapSlope r) (Icc l u) r ∧
      HasDerivWithinAt p.meanHessianTrace (-(cumulative p.law l) * p.overlapSlope r) (Icc l u) r) ∧
    p.meanHessianTrace 1 = 1 - p.meanOverlap 1

def GridStationarity : Prop :=
  GridKernel → GridCovariance →
  GridSupportBound ∧
  (∀ (V : Type) [Fintype V] (v : Variances V) (levels : List ℝ),
    1 ≤ Fintype.card V → v.Feasible → IsGrid levels →
    ∃ ν : OrderParameter, (Trial.mk v ν levels).minimizes ∧
      (Trial.mk v ν levels).energy = gridMinimum v levels) ∧
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ η : OrderParameter, IsTrialGrid η p.levels →
      let gap (r : ℝ) := cumulative η r - cumulative p.law r
      let f (θ : ℝ) := ({ p with law := mix p.law η θ } : Trial V).energy
      let d := (p.variances.2.1 / 2) * (∫ r in (0 : ℝ)..1, gap r * (p.meanOverlap r - r))
      IntervalIntegrable (fun r ↦ gap r * (p.meanOverlap r - r)) volume 0 1 ∧
      HasDerivWithinAt f d (Icc 0 1) 0 ∧
      d = (p.variances.2.1 / 2) * (∫ r : Icc (0 : ℝ) 1, p.massVariationLowerTail r ∂(η : Measure _) -
        ∫ r : Icc (0 : ℝ) 1, p.massVariationLowerTail r ∂(p.law : Measure _))) ∧
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ (n : ℕ), p.levels = scalarTrialNodes n → 0 < p.variances.2.1 →
      p.variances.2.1 * (Fintype.card V : ℝ) ≤ (n : ℝ) + 1 → p.minimizes →
      ∀ q : Icc (0 : ℝ) 1, 0 < atom p.law q →
        p.overlapSlope q ≤ 2 * Real.exp 2)

def GridVarianceDerivatives : Prop :=
  GridKernel → GridCovariance →
  GridTotalVarianceDerivative ∧ GridKernelVarianceDerivative ∧
  (∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    (∀ e : Bond V,
      HasDerivWithinAt (fun s ↦ ({ p with variances :=
        (Function.update p.variances.1 e s, p.variances.2) } : Trial V).energy)
        (p.bondSlope (fun e' ↦ if e' = e then 1 else 0)) (Ici 0) (p.variances.1 e)) ∧
    HasDerivWithinAt (fun c ↦ ({ p with variances := (p.variances.1, c, p.variances.2.2) } :
      Trial V).energy) p.auxiliarySlope (Ici 0) p.variances.2.1 ∧
    HasDerivWithinAt (fun γ ↦ ({ p with variances := (p.variances.1, p.variances.2.1, γ) } :
      Trial V).energy) p.fieldSlope (Ici 0) p.variances.2.2 ∧
    p.fieldSlope = p.meanHessianTrace 0 / 2 ∧
    (∀ (direction : Variances V),
      ContinuousOn (fun v : Variances V ↦
        let p' := ({ p with variances := v } : Trial V)
        (p'.bondSlope direction.1, p'.auxiliarySlope, p'.fieldSlope)) {v | v.Feasible})) ∧
  (∀ (V : Type) [Fintype V], 1 ≤ Fintype.card V →
    ∀ (ν : OrderParameter) (levels : List ℝ), IsTrialGrid ν levels →
    ∀ (base direction : Variances V) (a b : ℝ), a < b →
      (∀ s ∈ Icc a b, (base + s • direction).Feasible) →
      ∀ s ∈ Icc a b,
        let p (u : ℝ) := Trial.mk (base + u • direction) ν levels
        let derivative := (p s).bondSlope direction.1 + direction.2.1 * (p s).auxiliarySlope +
          direction.2.2 * (p s).fieldSlope
        HasDerivWithinAt (fun u ↦ (p u).energy) derivative (Icc a b) s ∧
        |derivative| ≤ (∑ e, |direction.1 e|) / (2 * Fintype.card V) +
          (|direction.2.1| + |direction.2.2|) / 2) ∧
  (∀ (t γ : ℝ), 0 ≤ t → 0 ≤ γ → ∀ (ν : OrderParameter) (levels : List ℝ),
    IsTrialGrid ν levels →
    (Trial.mk (V := Unit) (fun _ ↦ 0, t, γ) ν levels).energy = gridFunctional t γ ν levels)

def GridEnvelope : Prop :=
  ∀ (V : Type) [Fintype V] (levels : List ℝ) (base direction : Variances V) (a b : ℝ), a ≤ b →
    (∀ s ∈ Icc a b, ∃ ν, (Trial.mk (base + s • direction) ν levels).minimizes) →
    ∀ L : ℝ≥0,
      (∀ ν, IsTrialGrid ν levels → ∀ s ∈ Icc a b, ∃ d : ℝ,
        HasDerivWithinAt (fun u ↦ (Trial.mk (base + u • direction) ν levels).energy) d (Icc a b) s ∧
        |d| ≤ L) →
      let f (s : ℝ) := gridMinimum (base + s • direction) levels
      LipschitzOnWith L f (Icc a b) ∧
      (∀ s ∈ Ioo a b, ∀ d : ℝ, HasDerivAt f d s →
        ∀ ν, (Trial.mk (base + s • direction) ν levels).minimizes →
          HasDerivAt (fun u ↦ (Trial.mk (base + u • direction) ν levels).energy) d s) ∧
      (∀ᵐ s ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f s) ∧
      IntervalIntegrable (deriv f) volume a b ∧
      f b - f a = ∫ s in a..b, deriv f s

structure ScalarApproximationFacts (Φ : ℝ → ℝ → OrderParameter → ℝ) : Prop where
  agrees : ∀ t γ : ℝ, 0 ≤ t → 0 ≤ γ → IsParisiFunctional t γ (Φ t γ)
  attains : ∀ t γ : ℝ, 0 ≤ t → 0 ≤ γ → ∃ η, IsParisiMinimizer (Φ t γ) η
  cdfBound : ∀ t γ : ℝ, 0 ≤ t → 0 ≤ γ → ∀ η ν : OrderParameter,
    IntervalIntegrable (fun q ↦ |cumulative η q - cumulative ν q|) volume 0 1 ∧
    |Φ t γ η - Φ t γ ν| ≤ (t / 2) * (∫ q in (0 : ℝ)..1, |cumulative η q - cumulative ν q|)
  continuous : ContinuousOn (fun z : ℝ × ℝ × OrderParameter ↦ Φ z.1 z.2.1 z.2.2)
    (Ici 0 ×ˢ (Ici 0 ×ˢ univ))
  uniformError : ∀ t γ : ℝ, 0 ≤ t → 0 ≤ γ → ∀ η, IsParisiMinimizer (Φ t γ) η → ∀ n : ℕ,
    let gap := scalarMinimum t γ (scalarTrialNodes n) - Φ t γ η
    0 ≤ gap ∧ gap ≤ t / (2 * ((n : ℝ) + 1))
  minimizersTendsto : ∀ t γ : ℝ, 0 ≤ t → 0 ≤ γ → ∀ η,
    (∀ ν, IsParisiMinimizer (Φ t γ) ν ↔ ν = η) →
    ∀ (ts gs : ℕ → ℝ) (νs : ℕ → OrderParameter) (levels : ℕ → List ℝ),
      (∀ n, 0 ≤ ts n ∧ 0 ≤ gs n ∧ IsScalarGridMinimizer (ts n) (gs n) (νs n) (levels n)) →
      Tendsto ts atTop (𝓝 t) → Tendsto gs atTop (𝓝 γ) →
      Tendsto (fun n ↦ gridMesh (levels n)) atTop (𝓝 0) →
      Tendsto νs atTop (𝓝 η)

def GridScalarApproximation : Prop :=
  GridKernel → GridCovariance → GridStationarity → GridVarianceDerivatives →
  (∀ t : ℝ, 0 < t → ∃ U, ScalarGridResults t U) →
  ∃ Φ, ScalarApproximationFacts Φ

def WeightedPosterior : Prop :=
  GridKernel → GridCovariance → SpinGlass.Internal.InverseHessianVariance →
  ∀ (V : Type) [Fintype V] (p : Trial V), p.Valid →
    ∀ w : V → ℝ, ∀ l : Icc (0 : ℝ) 1 → ℝ,
      let g (zσ : (p.Noise → ℝ) × Config V) :=
        ∫ q : Icc (0 : ℝ) 1, l q * p.posteriorTest w q zσ.1 zσ.2 ∂(p.law : Measure _)
      let W := Matrix.diagonal w
      MemLp g 2 p.pathLaw ∧
      Integrable (fun q : Icc (0 : ℝ) 1 ↦ (l q) ^ 2 *
        p.expectAt q (fun b x ↦ Matrix.trace (W * p.hessian b q x * W * p.covariance b q x)))
        (p.law : Measure _) ∧
      variance g p.pathLaw ≤ ∫ q : Icc (0 : ℝ) 1, (l q) ^ 2 *
        p.expectAt q (fun b x ↦ Matrix.trace (W * p.hessian b q x * W * p.covariance b q x))
        ∂(p.law : Measure _)

def OverlapProjection : Prop :=
  GridKernel → GridCovariance → GridStationarity → WeightedPosterior →
  ∃ (C : ℝ) (Cproj : ℝ → ℝ), 0 ≤ C ∧
    (∀ α : ℝ, 0 < α → α < 1 / 2 → 0 ≤ Cproj α) ∧
    (SpinGlass.Internal.InverseHessianVariance → GridProjectionEstimate C Cproj)

def comparisonConstant (C t C_low C₁ : ℝ) : ℝ :=
  t + t * C_low + (t * C / 2) * (Real.sqrt 3 * max 1 (Real.sqrt (2 * C₁ / t)))

def deficitConstant (Cproj : ℝ → ℝ) (α : ℝ) : ℝ :=
  Cproj α / (4 * (1 - 2 * α) * (1 - α))

def StepPressureComparison : Prop :=
  GridKernel → GridCovariance → GridStationarity → GridVarianceDerivatives → GridEnvelope →
  ∀ (C : ℝ) (Cproj : ℝ → ℝ), 0 ≤ C → GridProjectionEstimate C Cproj →
    PhysicalHeat → PressureComparison (comparisonConstant C)

def StepPressureDeficit : Prop :=
  GridKernel → GridCovariance → GridStationarity → GridVarianceDerivatives → GridEnvelope →
  ∀ (Φ : ℝ → ℝ → OrderParameter → ℝ), ScalarApproximationFacts Φ →
    ∀ (C : ℝ) (Cproj : ℝ → ℝ),
      (∀ α : ℝ, 0 < α → α < 1 / 2 → 0 ≤ Cproj α) → GridProjectionEstimate C Cproj →
      PhysicalHeat → ∀ P μ, IsParisiPressure P μ → PressureDeficit (deficitConstant Cproj) P

def StepSKDerivatives : Prop :=
  GridKernel → GridCovariance → GridStationarity → GridVarianceDerivatives → GridEnvelope →
  ∀ (Φ : ℝ → ℝ → OrderParameter → ℝ), ScalarApproximationFacts Φ →
    ∀ (Cα : ℝ → ℝ) P μ, IsParisiPressure P μ → PhysicalHeat → PressureDeficit Cα P →
      SKDerivatives P μ

end
end SpinGlass.BP.GRID0
