module
public import Parisi.Local.Profile
public import Parisi.Cascade.Data

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace Parisi
open Local Cascade

def lowerEnvelope (p : Parameters) (C : ℝ) (h : ℝ) : ℝ :=
  Real.log 2 + |h| + p.t * C / 2

def LowerCavityBoundsStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), 1 ≤ C → ∀ P : Law (Overlaps C), GramLaw P →
    LipschitzWith 1 (cavityI p P) ∧
    ∀ h, ‖cavityI p P h‖ ≤ lowerEnvelope p C h

def LowerMeanBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (x : V → ℝ) (B : ℝ),
    (∀ i, ‖x i‖ ≤ B) → ‖mean x‖ ≤ B

def LowerMeanLipStatement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (f : V → ℝ → ℝ),
    (∀ i, LipschitzWith 1 (f i)) → LipschitzWith 1 (fun h => mean fun i => f i h)

def LowerBarBoundsStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (S : System), (∀ i, row S.K i ≤ C.val) →
    LipschitzWith 1 (barI p S.K) ∧ ∀ h, ‖barI p S.K h‖ ≤ lowerEnvelope p C.val h

def LowerEnvelopeIntegralStatement : Prop :=
  ∀ (p : Parameters) (C : ℝ), Integrable (lowerEnvelope p C) (gaussianReal 0 p.γ.toNNReal)

def LowerCompactNetStatement : Prop :=
  ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, LipschitzWith 1 (F n)) →
    (∀ h, Tendsto (fun n => F n h) atTop (𝓝 (f h))) →
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ Icc (-R) R, |F n h - f h| ≤ ε

def LowerDominatedStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
    Integrable (lowerEnvelope p C.val) (gaussianReal 0 p.γ.toNNReal) →
    (∀ n, LipschitzWith 1 (F n) ∧ ∀ h, ‖F n h‖ ≤ lowerEnvelope p C.val h) →
    (∀ h, Tendsto (fun n => F n h) atTop (𝓝 (f h))) →
      (∀ n, Integrable (F n) (gaussianReal 0 p.γ.toNNReal)) ∧
      Integrable f (gaussianReal 0 p.γ.toNNReal) ∧
      Tendsto (fun n => atField p (F n)) atTop (𝓝 (atField p f))

def LowerTrialRegularStatement : Prop :=
  ∀ p : Parameters,
    Measurable (Function.uncurry (phi p)) ∧
    (∀ ν h, ‖phi p ν h‖ ≤ lowerEnvelope p 1 h) ∧
    (∀ ν, Integrable (phi p ν) (gaussianReal 0 p.γ.toNNReal)) ∧
    ∀ (h : ℝ) (Y : Law OrderLaw), Integrable (fun ν => phi p ν h) Y.toMeasure

def LowerJointIntegralStatement : Prop :=
  ∀ (p : Parameters) (Y : Law OrderLaw),
    Integrable (Function.uncurry (phi p)) (Y.toMeasure.prod (gaussianReal 0 p.γ.toNNReal))

def LowerInterchangeStatement : Prop :=
  ∀ (p : Parameters) (Y : Law OrderLaw),
    Integrable (fun ν => atField p (phi p ν)) Y.toMeasure ∧
    Integrable (mixI p Y) (gaussianReal 0 p.γ.toNNReal) ∧
    (∫ ν, atField p (phi p ν) ∂Y.toMeasure) = atField p (mixI p Y)

def LowerIntegratePenaltyStatement : Prop :=
  ∀ (Y : Law OrderLaw) (f g : OrderLaw → ℝ) (a : ℝ),
    Integrable f Y.toMeasure → Integrable g Y.toMeasure →
      Integrable (fun ν => f ν - a * (1 - g ν)) Y.toMeasure ∧
      (∫ ν, f ν - a * (1 - g ν) ∂Y.toMeasure) =
        (∫ ν, f ν ∂Y.toMeasure) - a * (1 - ∫ ν, g ν ∂Y.toMeasure)

end Parisi
