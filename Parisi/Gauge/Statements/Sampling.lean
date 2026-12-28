module
public import Parisi.Gauge.Statements.Action

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local

section
variable {V : Type} [Fintype V] [DecidableEq V]

def gaugeLikelihood (a : Noise V) (t : Option (Spin V)) (z : Noise V) : ℝ :=
  match t with
  | none => spinWeight a z (allPlus V)
  | some τ => spinWeight a z (allPlus V) * spinWeight a z τ

def gaugeDraw (a : Noise V) (t : Option (Spin V)) (f : Noise V → ℝ) (z : Noise V) : ℝ :=
  match t with
  | none => ∑ σ, spinWeight a z σ * f (gaugeNoise σ z)
  | some τ => ∑ σ, spinWeight a z σ * spinWeight a z (spinProduct σ τ) * f (gaugeNoise σ z)

def gaugeSampleEq (a : Noise V) (t : Option (Spin V)) (f : Noise V → ℝ) : Prop :=
  (∫ z, gaugeDraw a t f z ∂(iid (Features V)).toMeasure) =
    2 ^ Fintype.card V * ∫ z, gaugeLikelihood a t z * f z ∂(iid (Features V)).toMeasure

def gaugeSampleIntegrable (a : Noise V) (t : Option (Spin V)) (f : Noise V → ℝ) : Prop :=
  Integrable (gaugeDraw a t f) (iid (Features V)).toMeasure ∧
  Integrable (fun z => gaugeLikelihood a t z * f z) (iid (Features V)).toMeasure

def gaugePortDraw (a : Noise V) (τ : Spin V) (f : Noise V → ℝ) (g : Noise V) : ℝ :=
  ∑ σ : Spin V, SpinGlass.monomialGibbsWeight (gaugeSites V) (gaugeSquares a) g σ *
    SpinGlass.monomialGibbsWeight (gaugeSites V) (gaugeSquares a) g (spinProduct σ τ) *
    f (gaugeReflect a (SpinGlass.disorderSignChange (gaugeSites V) g σ))

def gaugePortTest (a : Noise V) (τ : Spin V) (f : Noise V → ℝ) (g : Noise V) : ℝ :=
  SpinGlass.twoReplicaPosteriorWeight (gaugeSites V) (gaugeSquares a) g τ * f (gaugeReflect a g)

def gaugeTransport (a : Noise V) : Prop :=
  ∀ τ f,
    (∫ z, gaugeDraw a (some τ) f z ∂(iid (Features V)).toMeasure) =
      (∫ g, gaugePortDraw a τ f g ∂SpinGlass.standardGaussianVector (Features V)) ∧
    (∫ z, gaugeLikelihood a (some τ) z * f z ∂(iid (Features V)).toMeasure) =
      (∫ g, gaugePortTest a τ f g ∂SpinGlass.standardGaussianVector (Features V)) ∧
    (Integrable (fun z => gaugeLikelihood a (some τ) z * f z) (iid (Features V)).toMeasure →
      Integrable (gaugePortTest a τ f) (SpinGlass.standardGaussianVector (Features V)))

def gaugeSumIdentities (a : Noise V) : Prop :=
  (∀ f z, ∑ τ : Spin V, gaugeDraw a (some τ) f z = gaugeDraw a none f z) ∧
  ∀ z, ∑ τ : Spin V, gaugeLikelihood a (some τ) z = gaugeLikelihood a none z

end

def GaugeTransportStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    gaugeCharacters V → gaugeDictionary a →
    (iid (Features V)).toMeasure = SpinGlass.standardGaussianVector (Features V) →
    Function.Involutive (gaugeReflect a) → MeasurableEmbedding (gaugeReflect a) →
    MeasurePreserving (gaugeReflect a) (iid (Features V)).toMeasure (iid (Features V)).toMeasure →
    gaugeTransport a

def GaugeConstantStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeTransport a →
    ∀ τ : Spin V, gaugeSampleEq a (some τ) (fun _ => 1)

def GaugeWeightedStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeTransport a →
    ∀ (τ : Spin V) (f : Noise V → ℝ),
      Integrable (fun z => gaugeLikelihood a (some τ) z * f z) (iid (Features V)).toMeasure →
      gaugeSampleEq a (some τ) f

def GaugeSumIdentitiesStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    (∀ z, ∑ σ, spinWeight a z σ = 1) → gaugeSumIdentities a

def GaugeSampleBoundsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    (∀ σ : Spin V, MeasurePreserving (gaugeNoise σ)
      (iid (Features V)).toMeasure (iid (Features V)).toMeasure) →
    ∀ t f, Integrable f (iid (Features V)).toMeasure → gaugeSampleIntegrable a t f

def GaugeMarginalizeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeSumIdentities a →
    ∀ f, (∀ τ, gaugeSampleIntegrable a (some τ) f) →
      (∀ τ, gaugeSampleEq a (some τ) f) → gaugeSampleEq a none f

def GaugeSamplingStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    2 ^ Fintype.card V * (∫ z, gaugeLikelihood a none z ∂(iid (Features V)).toMeasure) = 1 ∧
    ∀ t f, Integrable f (iid (Features V)).toMeasure →
      gaugeSampleIntegrable a t f ∧ gaugeSampleEq a t f

end Parisi
