module
public import Parisi.Local.Analysis
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local

def gaugeSites (V : Type) [DecidableEq V] : Features V → Finset V :=
  Sum.elim (fun i => {i}) (fun e => e.val.toFinset)

def gaugeSquares {I : Type} (a : I → ℝ) (j : I) : ℝ := a j ^ 2

def gaugeParity {I : Type} (a : I → ℝ) (j : I) : ℝ := if a j < 0 then -1 else 1

def gaugeReflect {I : Type} (a z : I → ℝ) (j : I) : ℝ := gaugeParity a j * z j

def gaugeCharacters (V : Type) [DecidableEq V] : Prop :=
  (∀ (σ : Spin V) j, SpinGlass.spinMonomial (gaugeSites V) j σ = feature σ j) ∧
  ∀ (σ : Spin V) z, SpinGlass.disorderSignChange (gaugeSites V) z σ = gaugeNoise σ z

def gaugeDictionary {V : Type} [Fintype V] [DecidableEq V] (a : Noise V) : Prop :=
  ∀ z : Noise V,
    (∀ σ, SpinGlass.monomialExponent (gaugeSites V) (gaugeSquares a) (gaugeReflect a z) σ =
      amplitudeEnergy a z σ) ∧
    SpinGlass.monomialPartition (gaugeSites V) (gaugeSquares a) (gaugeReflect a z) =
      partition (amplitudeEnergy a z) ∧
    ∀ σ, SpinGlass.monomialGibbsWeight (gaugeSites V) (gaugeSquares a) (gaugeReflect a z) σ =
      spinWeight a z σ

def gaugeRegular {V : Type} [Fintype V] [DecidableEq V] (a : Noise V) : Prop :=
  (∀ z, 0 < partition (amplitudeEnergy a z)) ∧
  (∀ σ, Continuous (fun z => spinWeight a z σ)) ∧
  (∀ z σ, 0 < spinWeight a z σ ∧ spinWeight a z σ ≤ 1) ∧
  ∀ z, ∑ σ, spinWeight a z σ = 1

def GaugeReferenceStatement : Prop :=
  ∀ (I : Type) [Fintype I], (iid I).toMeasure = SpinGlass.standardGaussianVector I

def GaugeCharactersStatement : Prop :=
  ∀ (V : Type) [DecidableEq V], gaugeCharacters V ∧
    ∀ (σ τ : Spin V) i, sign (spinProduct σ τ i) = sign (σ i) * sign (τ i)

def GaugeReflectionStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ),
    Function.Involutive (gaugeReflect a) ∧ MeasurableEmbedding (gaugeReflect a) ∧
    MeasurePreserving (gaugeReflect a) (iid I).toMeasure (iid I).toMeasure ∧
    MeasurePreserving (gaugeReflect a) (volume : Measure (I → ℝ)) volume

def GaugeDictionaryStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], gaugeCharacters V →
    ∀ a : Noise V, gaugeDictionary a

def GaugePreservingStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], gaugeCharacters V →
    (iid (Features V)).toMeasure = SpinGlass.standardGaussianVector (Features V) →
    ∀ σ : Spin V, MeasurePreserving (gaugeNoise σ)
      (iid (Features V)).toMeasure (iid (Features V)).toMeasure

def GaugeEquivarianceStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], gaugeCharacters V →
    ∀ a : Noise V, gaugeDictionary a → ∀ σ τ z,
      spinWeight a (gaugeNoise σ z) τ = spinWeight a z (spinProduct σ τ)

def GaugeWeightsStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    (∀ z, 0 < partition (amplitudeEnergy a z)) → gaugeRegular a

def GaugeEncodingStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    gaugeCharacters V ∧ gaugeDictionary a

def GaugeActionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    (∀ σ : Spin V, Measurable (gaugeNoise σ) ∧
      (iid (Features V)).map (gaugeNoise σ) = iid (Features V)) ∧
    ∀ σ τ z, spinWeight a (gaugeNoise σ z) τ = spinWeight a z (spinProduct σ τ)

end Parisi
