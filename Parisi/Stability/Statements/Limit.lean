module
public import Parisi.Stability.Statements.Moment

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Contracts

def stabilityPhiIntegrableStatement : Prop :=
  FiniteRecursionStatement → WeakLawsStatement →
  ∀ (p : Parameters) (Y : Law OrderLaw) (h : ℝ),
    Integrable (fun ν => phi p ν h) Y.toMeasure

def stabilityTailIntegralStatement : Prop :=
  ∀ (p : Parameters) (Y : Law OrderLaw) (h : ℝ),
    Integrable (fun ν => phi p ν h) Y.toMeasure →
    Integrable (fun ν => moment ν 1) Y.toMeasure →
    let r := fun ν => phi p ν h - h - p.t / 2 * (1 - moment ν 1)
    Integrable r Y.toMeasure ∧
    (∫ ν, r ν ∂Y.toMeasure) = mixI p Y h - h - p.t / 2 * (1 - stabilityMoment Y)

def stabilityIntegratedTailStatement : Prop :=
  FiniteRecursionStatement → WeakLawsStatement →
  ∀ (p : Parameters) (Y : Law OrderLaw) (h : ℝ), 0 ≤ h →
    mixI p Y h - h - p.t / 2 * (1 - stabilityMoment Y) ∈ Icc 0 (Real.exp (2*p.t - 2*h))

def stabilityTailSqueezeStatement : Prop :=
  ∀ (t b : ℝ) (f : ℝ → ℝ),
    (∀ h, 0 ≤ h → f h - b ∈ Icc 0 (Real.exp (2*t - 2*h))) →
    Tendsto f atTop (𝓝 b)

def stabilityTailStatement : Prop :=
  FiniteRecursionStatement → WeakLawsStatement →
  ∀ (p : Parameters) (Y : Law OrderLaw),
    Tendsto (fun h => mixI p Y h - h) atTop (𝓝 (p.t / 2 * (1 - stabilityMoment Y)))

def stabilityPointwiseStatement : Prop :=
  ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
      ∀ h ∈ Icc (-R) R, |f n h - g h| ≤ ε) →
    ∀ h : ℝ, Tendsto (fun n => f n h) atTop (𝓝 (g h))

def stabilityCluster (p : Parameters) (D : ℕ → System) (Y : Law OrderLaw) : Prop :=
  (∀ h, Tendsto (fun n => barI p (D n).K h) atTop (𝓝 (mixI p Y h))) ∧
  Integrable (mixI p Y) (gaussianReal 0 p.γ.toNNReal) ∧
  Tendsto (fun n => atField p (barI p (D n).K)) atTop (𝓝 (atField p (mixI p Y))) ∧
  Tendsto (fun n => stabilityComplement p (D n)) atTop (𝓝 (stabilityMoment Y))

def stabilityClusterStatement : Prop :=
  SensitivityStatement → ProfileStatement → LowerStatement →
  CascadeClassificationStatement → WeakLawsStatement →
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Y : Law OrderLaw),
    regular C D → convergesToMixture p C D Y → stabilityCluster p D Y

def stabilityConstantStatement : Prop :=
  ∀ (p : Parameters) (D E : ℕ → System) (Y Z : Law OrderLaw),
    stabilityCluster p D Y → stabilityCluster p E Z → stabilityCenteredClose p D E →
    ∀ h, mixI p Z h - mixI p Y h = mixI p Z 0 - mixI p Y 0

def stabilityMomentEqStatement : Prop :=
  ∀ (p : Parameters) (D E : ℕ → System) (Y Z : Law OrderLaw),
    stabilityCluster p D Y → stabilityCluster p E Z → stabilityComplementClose p D E →
    stabilityMoment Z = stabilityMoment Y

def stabilityTailIdentifyStatement : Prop :=
  FiniteRecursionStatement → WeakLawsStatement →
  ∀ (p : Parameters) (Y Z : Law OrderLaw), stabilityMoment Z = stabilityMoment Y →
    (∀ h, mixI p Z h - mixI p Y h = mixI p Z 0 - mixI p Y 0) →
    mixI p Z = mixI p Y

def stabilityIdentifyStatement : Prop :=
  FiniteRecursionStatement → WeakLawsStatement →
  ∀ (p : Parameters) (D E : ℕ → System) (Y Z : Law OrderLaw),
    stabilityCluster p D Y → stabilityCluster p E Z →
    stabilityCenteredClose p D E → stabilityComplementClose p D E →
    mixI p Z = mixI p Y

end Parisi
