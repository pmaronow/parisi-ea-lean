module
public import Parisi.Core.Interface
public import Parisi.Local.Interface
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped MeasureTheory
namespace Parisi
open Local Contracts

abbrev FaSample (V : Type) := Noise V × (ℕ → Spin V)

variable {V : Type}

def faX (ω : FaSample V) : Noise V := gaugeNoise (ω.2 0) ω.1

variable [Fintype V] [DecidableEq V]

def faJoint (p : Parameters) (K : Profile V) (Q : Law (FaSample V)) : Prop :=
  Measurable (profileKernel p K).realized ∧ Measurable (replicas (X := Spin V)) ∧
  ∃ κ : Kernel (Noise V) (ℕ → Spin V), IsMarkovKernel κ ∧
    (∀ z, κ z = (replicas ((profileKernel p K).realized z)).toMeasure) ∧
    Q.toMeasure = (iid (Features V)).toMeasure ⊗ₘ κ

def faCoupled (p : Parameters) (K : Profile V) (Q : Law (FaSample V)) (P : Law (Noise V)) : Prop :=
  faJoint p K Q ∧ MeasurePreserving Prod.fst Q.toMeasure (iid (Features V)).toMeasure ∧
  MeasurePreserving faX Q.toMeasure P.toMeasure ∧ strongLaw 1 P

def faMassStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (z : Noise V) (σ : Spin V),
    ((profileKernel p K).realized z).toMeasure.real {σ} = spinWeight (amplitudes p K) z σ

def faRealizedMeasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    (∀ z σ, ((profileKernel p K).realized z).toMeasure.real {σ} =
      spinWeight (amplitudes p K) z σ) →
    Measurable (profileKernel p K).realized

def faKernelStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
    Measurable (profileKernel p K).realized → Measurable (replicas (X := Spin V)) →
    ∃ Q : Law (FaSample V), faJoint p K Q ∧
      MeasurePreserving Prod.fst Q.toMeasure (iid (Features V)).toMeasure

def faXMeasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Measurable (faX (V := V))

def faFirstSpinStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (z : Noise V) (g : Spin V → ℝ),
    (∀ σ, ((profileKernel p K).realized z).toMeasure.real {σ} = spinWeight (amplitudes p K) z σ) →
    Integrable (fun σ => g (σ 0)) (replicas ((profileKernel p K).realized z)).toMeasure ∧
    (∫ σ, g (σ 0) ∂(replicas ((profileKernel p K).realized z)).toMeasure) =
      ∑ τ, spinWeight (amplitudes p K) z τ * g τ

def faBoundedTestStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (Q : Law (FaSample V)) (f : Noise V → ℝ),
    faJoint p K Q → Measurable (faX (V := V)) → Measurable f → (∀ x, |f x| ≤ 1) →
    (∀ z, (∫ σ, f (gaugeNoise (σ 0) z) ∂(replicas ((profileKernel p K).realized z)).toMeasure) =
      ∑ τ, spinWeight (amplitudes p K) z τ * f (gaugeNoise τ z)) →
    (∫ ω, f (faX ω) ∂Q.toMeasure) =
      ∫ z, ∑ τ, spinWeight (amplitudes p K) z τ * f (gaugeNoise τ z) ∂(iid (Features V)).toMeasure

def faIndicatorsStatement : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y] (Q : Law Ω) (P : Law Y) (X : Ω → Y),
    Measurable X → (∀ f : Y → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
      (∫ ω, f (X ω) ∂Q.toMeasure) = ∫ y, f y ∂P.toMeasure) →
    MeasurePreserving X Q.toMeasure P.toMeasure

def faLawStatement : Prop :=
  GaugeStatement → ReplicasStatement →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V),
      ∃ (Q : Law (FaSample V)) (P : Law (Noise V)), faCoupled p K Q P

end Parisi
