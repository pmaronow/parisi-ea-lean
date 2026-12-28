module
public import Parisi.Core.Base

@[expose] public section
open MeasureTheory

namespace Parisi

def spinKernelFeatureStatement : Prop :=
  ∀ (V : Type) (σ : Spin V) (e : Features V), |feature σ e| = 1

def spinKernelAmplitudeBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a z : Noise V) (σ : Spin V),
    |amplitudeEnergy a z σ| ≤ ∑ e, |a e * z e|

def spinKernelSandwichStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (D : ℝ),
    (∀ σ, |H σ| ≤ D) →
    (Fintype.card (Spin V) : ℝ) * Real.exp (-D) ≤ partition H ∧
    partition H ≤ (Fintype.card (Spin V) : ℝ) * Real.exp D

def spinKernelLogIntervalStatement : Prop :=
  ∀ m z D : ℝ, 1 ≤ m → m * Real.exp (-D) ≤ z → z ≤ m * Real.exp D →
    |Real.log z| ≤ Real.log m + D

def spinKernelLogBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Spin V → ℝ) (D : ℝ),
    (∀ σ, |H σ| ≤ D) →
    |Real.log (partition H)| ≤ Real.log (Fintype.card (Spin V) : ℝ) + D

def spinKernelCoordinateStatement : Prop :=
  ∀ (I : Type) (i : I), Integrable (fun z : I → ℝ => z i) (iid I).toMeasure

def spinKernelEnvelopeStatement : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → ℝ) (c : ℝ),
    Integrable (fun z : I → ℝ => c + ∑ i, |a i * z i|) (iid I).toMeasure

def spinKernelAmplitudeMeasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V) (σ : Spin V),
    Measurable (fun z => amplitudeEnergy a z σ)

def spinKernelLogIntegrableStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (a : Noise V),
    Integrable (fun z => Real.log (partition (amplitudeEnergy a z))) (iid (Features V)).toMeasure

def spinKernelDeleteStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    ∀ i : V, ∀ z, ∀ τ, (deleteSite p K i).hamiltonian z τ =
      profileEnergy p (cavityProfile K i) z τ

def spinKernelProfileStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    Measurable (profileKernel p K).realized ∧
    Integrable (fun z => Real.log (partition (profileEnergy p K z))) (iid (Features V)).toMeasure ∧
    ∀ i : V, ∀ z, ∀ τ, (deleteSite p K i).hamiltonian z τ =
      profileEnergy p (cavityProfile K i) z τ

end Parisi
