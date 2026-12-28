module

public import Parisi.Local.Analysis
public import Parisi.Vendor.Spin.SpinGlassOrder.Interpolation

@[expose] public section
noncomputable section
namespace Parisi
open Local MeasureTheory

def ccSites (V : Type) [DecidableEq V] : Features V → Finset V :=
  Sum.elim (fun i => {i}) (fun e => e.val.toFinset)

def CcFeaturesStatement : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Spin V) (k : Features V),
    SpinGlass.spinMonomial (ccSites V) k σ = feature σ k

def CcEnergyStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ)
      (z : Noise V) (σ : Spin V),
    amplitudeEnergy (varianceAmplitude h s) z σ =
      SpinGlass.monomialExponent (ccSites V) (Sum.elim h s) z σ

def CcPartitionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ) (z : Noise V),
    partition (amplitudeEnergy (varianceAmplitude h s) z) =
      SpinGlass.monomialPartition (ccSites V) (Sum.elim h s) z

def CcWeightStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ)
      (z : Noise V) (σ : Spin V),
    spinWeight (varianceAmplitude h s) z σ =
      SpinGlass.monomialGibbsWeight (ccSites V) (Sum.elim h s) z σ

def CcGaussianStatement : Prop :=
  ∀ (I : Type) [Fintype I], (iid I).toMeasure = SpinGlass.standardGaussianVector I

def CcPressureStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ),
    Integrable (fun z => Real.log (partition (amplitudeEnergy (varianceAmplitude h s) z)))
      (iid (Features V)).toMeasure ∧
    free h s = SpinGlass.monomialPressure (ccSites V) (Sum.elim h s)

def CcPressureAdapterStatement : Prop :=
  CcGaussianStatement → CcPartitionStatement → CcPressureStatement

def CcReplicaSquareStatement : Prop :=
  CcFeaturesStatement → CcWeightStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ)
      (e : Edge V) (z : Noise V),
    let p := spinWeight (varianceAmplitude h s) z
    let pair := ∑ σ, ∑ τ, p σ * p τ * edgeSign (spinProduct σ τ) e
    (∑ σ, p σ * edgeSign σ e) ^ 2 = pair ∧
    pair = (SpinGlass.meanSpinMonomial (ccSites V) (Sum.elim h s) z (.inr e)) ^ 2

def CcSquareStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ)
      (e : Edge V) (z : Noise V),
    (∑ σ, spinWeight (varianceAmplitude h s) z σ * edgeSign σ e) ^ 2 =
      (SpinGlass.meanSpinMonomial (ccSites V) (Sum.elim h s) z (.inr e)) ^ 2

def CcMomentBoundStatement : Prop :=
  CcSquareStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ) (e : Edge V),
    let f := fun z => (∑ σ, spinWeight (varianceAmplitude h s) z σ * edgeSign σ e) ^ 2
    Continuous f ∧ (∀ z, ‖f z‖ ≤ 1) ∧ Integrable f (iid (Features V)).toMeasure

def CcSlopeStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (h : V → ℝ) (s : Edge V → ℝ) (e : Edge V),
    Integrable (fun z => (∑ σ, spinWeight (varianceAmplitude h s) z σ * edgeSign σ e) ^ 2)
      (iid (Features V)).toMeasure ∧
    SpinGlass.monomialVarianceSlope (ccSites V) (Sum.elim h s) (.inr e) =
      (1 - edgeMoment h s e) / 2

def CcModelStatement : Prop := CcPressureStatement ∧ CcSlopeStatement

end Parisi
