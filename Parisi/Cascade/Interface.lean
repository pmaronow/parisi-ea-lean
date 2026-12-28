module
public import Parisi.Cascade.Data

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
namespace Parisi.Contracts
open Parisi.Cascade

def PoissonArrivalStatement : Prop :=
  ∀ a : ℝ, a ∈ Ioo (0 : ℝ) 1 → ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
    (∫⁻ e, expMinus (cloudSum f e) ∂(arrivals a).toMeasure) =
      expMinus (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-f x)) ∂intensity a)

def PoissonWeightsStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    Measurable (weights m) ∧
    (∀ᵐ ω ∂(forestLaw m).toMeasure, 0 < totalMass m ω ∧ totalMass m ω < ∞) ∧
    Integrable (fun ω => Real.log (totalMass m ω).toReal) (forestLaw m).toMeasure ∧
    (∀ b : ℝ, 0 < b → (∀ i, b < m i) →
      Integrable (fun ω => Real.rpow (totalMass m ω).toReal b) (forestLaw m).toMeasure) ∧
    ∀ᵐ ω ∂(forestLaw m).toMeasure, ∀ α,
      (weights m ω).toMeasure {α} = leafMass m ω α / totalMass m ω

def CascadeMarkingStatement : Prop :=
  ∀ (r : ℕ) (m : Fin r → ℝ), ValidLevels m →
    ∀ (T : Type) [MeasurableSpace T] (ν : Fin r → Law T) (X : (Fin r → T) → ℝ),
      MarkEnvelope ν X →
      (∀ᵐ p ∂markedLaw m ν,
        Integrable (fun α => Real.exp (X (pathMarks α p.2))) p.1.toMeasure ∧
        0 < markedSum X p.1 p.2) ∧
      Integrable (fun p => markedSum X p.1 p.2) (markedLaw m ν) ∧
      Integrable (fun p => (markedSum X p.1 p.2)⁻¹) (markedLaw m ν) ∧
      Integrable (fun p => Real.log (markedSum X p.1 p.2)) (markedLaw m ν) ∧
      (∫ p, Real.log (markedSum X p.1 p.2) ∂markedLaw m ν) = markRec r m ν X

def AtomicApproximationStatement : Prop :=
  Dense {ν : OrderLaw | finiteLaw ν} ∧
    (∀ ν : OrderLaw, finiteLaw ν → ∃ (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q) ∧
    ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
      ValidLevels (levels ν q)

def CascadeSamplesStatement : Prop :=
  ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
    ∃ P : Law Arr, P.toMeasure = sampled (levels ν q) q ∧ IsCascade ν P

def GramDuplicationStatement : Prop :=
  (∀ P : Law Arr, GG P → BorelGG P) ∧
  (∀ P : Law Arr, UnitGG P →
    ∀ᵐ R ∂P.toMeasure, (∀ i j, 0 ≤ (R i j).val) ∧
      ∀ i j k, min (R i k).val (R j k).val ≤ (R i j).val)

def GramUniquenessStatement : Prop :=
  ∀ P Q : Law Arr, UnitGG P → UnitGG Q →
    P.map (fun R => R 0 1) = Q.map (fun R => R 0 1) → P = Q

def CascadeClassificationStatement : Prop :=
  Targets.cascade_uniqueStatement ∧ Continuous rpc ∧
    (∀ P : Law Arr, UnitGG P → ∃ ν : OrderLaw, P = rpc ν) ∧
    ∀ (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ), AtomicGrid ν q →
      sampled (levels ν q) q = (rpc ν).toMeasure

def HilbertRepresentationStatement : Prop :=
  ∀ P : Law Arr, GramLaw P → (∀ᵐ R ∂P.toMeasure, ∀ i, (R i i).val = 1) →
    ∃ D : Law (Law Hilbert), Represents P D

def DirectingStatement : Prop :=
  Targets.directingLaw_uniqueStatement

def ScalarSmoothingStatement : Prop :=
  (∀ s : ℝ, 0 ≤ s → ∀ h, smooth 1 s terminal h = terminal h + s/2) ∧
  ∀ θ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ s →
    ∀ f : ℝ → ℝ, LipschitzWith 1 f →
      LipschitzWith 1 (smooth θ s f) ∧
      (∀ h, Integrable (fun z => f (h + Real.sqrt s * z)) standard ∧
        Integrable (fun z => Real.exp (θ * f (h + Real.sqrt s * z))) standard) ∧
      (∀ c h, smooth θ s (fun x => f x + c) h = smooth θ s f h + c) ∧
      (∀ v : ℝ, 0 ≤ v → smooth θ s (smooth θ v f) = smooth θ (s+v) f) ∧
      smooth θ 0 f = f

def NormalRealizationStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I],
    (∃ B : Matrix I I ℝ → I → I → ℝ, ContinuousOn B {A | A.PosSemidef} ∧
      ∀ A : Matrix I I ℝ, A.PosSemidef → ∀ i k, (∑ j, B A i j * B A k j) = A i k) ∧
    ∀ (J : Type) [Fintype J] (A : Matrix I I ℝ) (B : I → J → ℝ),
      (∀ i k, (∑ j, B i j * B k j) = A i k) →
        A.PosSemidef ∧
        (iid J).toMeasure.map (fun z i => ∑ j, B i j * z j) =
          (multivariateGaussian 0 A).map (fun y i => y i)

def CavityApproximationStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C →
    (∀ h, ContinuousOn (fun P : Law (Overlaps C) => cavityI p P h) {P | GramLaw P}) ∧
    ∀ P : Law (Overlaps C), GramLaw P →
      (∀ h, Tendsto (fun n => cavityN p P n h) atTop (𝓝 (cavityI p P h))) ∧
      (∀ (n : ℕ), 0 < n → ∀ h, |cavityN p P n h - cavityI p P h| ≤
        4 * Real.exp (2 * p.t * C) / Real.sqrt n) ∧
      (∀ h, terminal h ≤ cavityI p P h ∧ cavityI p P h ≤ terminal h + p.t*C/2) ∧
      (∀ h, cavityI p P (-h) = cavityI p P h) ∧
      Differentiable ℝ (cavityI p P) ∧
      (∀ h, |deriv (cavityI p P) h| ≤ 1) ∧
      LipschitzWith 1 (deriv (cavityI p P))

def CavityEvaluationStatement : Prop :=
  CavityApproximationStatement ∧
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C →
    ∀ (P : Law (Overlaps C)) (Q : Law (Law ℝ)), GramLaw P → GaussianBlocks p P Q →
    ∀ h, (∀ᵐ ν ∂Q.toMeasure,
      Integrable (fun y => 2 * Real.cosh (h + y)) ν.toMeasure ∧
        Integrable (fun y => Real.exp y) ν.toMeasure ∧
        Integrable (fun y => Real.exp (-y)) ν.toMeasure ∧ 0 < coshMean h ν) ∧
      Integrable (fun ν => Real.log (coshMean h ν)) Q.toMeasure ∧
      cavityI p P h = ∫ ν, Real.log (coshMean h ν) ∂Q.toMeasure

def FiniteRecursionStatement : Prop :=
  Targets.recursion_uniqueStatement ∧
  ∀ p : Parameters, Continuous (functional p) ∧
    ∀ (ν : OrderLaw) (h : ℝ),
      cavityI p (rpc ν) h = phi p ν h ∧
      phi p ν h - |h| - p.t / 2 * (1 - moment ν 1) ∈ Icc 0 (Real.exp (2*p.t - 2*|h|))

def ParisiConvexityStatement : Prop :=
  ∀ (p : Parameters) (μ ν : OrderLaw), μ ≠ ν →
    ∀ θ : UnitQ, θ.val ∈ Ioo (0 : ℝ) 1 →
      ∀ h : ℝ, phi p (mix μ ν θ) h <
        (1-θ.val) * phi p μ h + θ.val * phi p ν h

def ParisiMinimumStatement : Prop :=
  Targets.minimizer_uniqueStatement ∧
  ∀ (p : Parameters), Continuous (functional p) ∧
    ∀ (μ ν : OrderLaw) (θ : UnitQ),
      functional p (mix μ ν θ) ≤
        (1-θ.val) * functional p μ + θ.val * functional p ν

def WeightedInterpolationStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (w : I → ℝ),
    (∀ i, 0 ≤ w i) → 0 < ∑ i, w i →
    ∀ A B : Matrix I I ℝ, A.PosSemidef → B.PosSemidef →
      (∀ i j, B i j ≤ A i j) → ∀ D : ℝ, (∀ i, A i i - B i i ≤ D) →
        weightedLog w A ≤ weightedLog w B + D/2

def GuerraFiniteStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (h : V → ℝ) (ν : OrderLaw), finiteLaw ν →
      fixedPressure p h ≤ mean (fun i => phi p ν (h i)) - p.t/4 * (1 - moment ν 2)

def GuerraStatement : Prop :=
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (ν : OrderLaw),
    pressure p (skK V) ≤ functional p ν

def AtFixedPointStatement : Prop :=
  Targets.fixedPoint_uniqueStatement ∧
  ∀ (p : Parameters) (s : UnitQ),
    (s < fixedPoint p → s.val < ∫ z, Real.tanh (fieldAt p s z) ^ 2 ∂standard) ∧
    (fixedPoint p < s → (∫ z, Real.tanh (fieldAt p s z) ^ 2 ∂standard) < s.val)

def AtVariationStatement : Prop :=
  ∀ p : Parameters, 1 < atValue p → 0 < variance p

def AtCurvatureStatement : Prop :=
  ∀ p : Parameters, atValue p ≤ 1 → parisiMeasure p = diracProba (fixedPoint p)

def AtCriterionStatement : Prop :=
  ∀ p : Parameters, (1 < atValue p → 0 < variance p) ∧
    (atValue p ≤ 1 → parisiMeasure p = diracProba (fixedPoint p))

end Parisi.Contracts
