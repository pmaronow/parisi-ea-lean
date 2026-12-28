module
public import Parisi.Gauge.Statements.Measures
public import Parisi.Vendor.BL.SpinGlassOrder.PosteriorGaussian

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Parisi
open Local

def gaugeReweight {X : Type} [MeasurableSpace X] (μ : Measure X) (R : X → X) : Prop :=
  ∀ f : X → ℝ≥0∞, (μ.withDensity f).map R = μ.withDensity (f ∘ R)

def gaugeCopies {V : Type} (t : Option (Spin V)) : ℝ :=
  match t with
  | none => 1
  | some _ => 2

section
variable {V : Type} [Fintype V] [DecidableEq V]

def gaugeBackground (a : Noise V) (t : Option (Spin V)) (z : Noise V) : ℝ :=
  match t with
  | none => SpinGlass.gaussianQuadratic z - amplitudeEnergy a z (allPlus V)
  | some τ => SpinGlass.gaussianQuadratic z - amplitudeEnergy a z (allPlus V) - amplitudeEnergy a z τ

def gaugeLogPartition (a z : Noise V) : ℝ := Real.log (partition (amplitudeEnergy a z))

def gaugePotential (a : Noise V) (t : Option (Spin V)) (z : Noise V) : ℝ :=
  gaugeBackground a t z + gaugeCopies t * gaugeLogPartition a z

def gaugeVolumeEq (a : Noise V) (t : Option (Spin V)) : Prop :=
  gaugeRaw a t = volume.withDensity fun z => ENNReal.ofReal (Real.exp (-gaugePotential a t z))

end

def GaugeReweightStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (R : X → X),
    Function.Involutive R → MeasurableEmbedding R → MeasurePreserving R μ μ → gaugeReweight μ R

def GaugeMarginalDensityStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    (iid (Features V)).toMeasure = SpinGlass.standardGaussianVector (Features V) →
    gaugeVolumeEq a none

def GaugeJointDensityStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeDictionary a →
    (iid (Features V)).toMeasure = SpinGlass.standardGaussianVector (Features V) →
    gaugeReweight (iid (Features V)).toMeasure (gaugeReflect a) →
    gaugeReweight volume (gaugeReflect a) →
    ∀ τ, gaugeVolumeEq a (some τ)

def GaugeScaleDensityStatement : Prop :=
  ∀ (X : Type) [MeasureSpace X] (P : Law X) (m : ℝ) (U : X → ℝ), 0 < m →
    ENNReal.ofReal m • P.toMeasure =
      volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-U z))) →
    densityOn P Set.univ U

def GaugeDensityStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V), gaugeRegular a →
    ∀ (t : Option (Spin V)) (P : Law (Noise V)),
      0 < gaugeMass a t → gaugeNormalized a t P → densityOn P Set.univ (gaugePotential a t)

end Parisi
