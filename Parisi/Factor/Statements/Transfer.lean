module
public import Parisi.Factor.Statements.Observables

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local

variable {V : Type} {n : ℕ} [Fintype V] [DecidableEq V]

def faTerm (p : Parameters) (K : Profile V) (F : Test n) (φ : ℝ → ℝ → ℂ)
    (i : V) (ω : FaSample V) : ℂ :=
  factorTerm p K i F φ ω.1 ω.2

def faTermEq (p : Parameters) (K : Profile V) (F : Test n) (φ : ℝ → ℝ → ℂ)
    (i : V) : Prop :=
  ∀ ω, faTerm p K F φ i ω =
    (↑(faValue K F i ω.2 - fullMean p K i F) : ℂ) * faField p K φ (faX ω) i

def faTermEqStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (φ : ℝ → ℝ → ℂ) (i : V), faTermEq p K F φ i

def faProductStatement : Prop :=
  ∀ (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S] (Q : Law Ω)
    (r : Ω → S) (f : S → ℝ) (c : ℝ) (g : Ω → ℂ), Measurable r → faBounded f →
    Integrable g Q.toMeasure →
    Integrable (fun x => (↑(f (r x) - c) : ℂ) * g x) Q.toMeasure

def faFixedFieldStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Law (Spin V)) (g : Spin V → ℂ),
    (∃ B : ℝ, ∀ σ, ‖g σ‖ ≤ B) → Integrable (fun σ => g (σ 0)) (replicas G).toMeasure

def faTermL1Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (φ : ℝ → ℝ → ℂ) (Q : Law (FaSample V)) (P : Law (Noise V)),
    faCoupled p K Q P → faSpinData p K F Q → faFieldData p K φ P →
    ∀ i, Integrable (faTerm p K F φ i) Q.toMeasure ∧
      ∀ z, Integrable (factorTerm p K i F φ z)
        (replicas ((profileKernel p K).realized z)).toMeasure

def faFubiniStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (φ : ℝ → ℝ → ℂ) (Q : Law (FaSample V)) (i : V), faJoint p K Q →
    Integrable (faTerm p K F φ i) Q.toMeasure →
    (∀ z, Integrable (factorTerm p K i F φ z)
      (replicas ((profileKernel p K).realized z)).toMeasure) →
    factorIntegrable p K i F φ ∧
    factorCov p K i F φ = ∫ ω, faTerm p K F φ i ω ∂Q.toMeasure

def faTransferred (p : Parameters) (K : Profile V) (F : Test n) (φ : ℝ → ℝ → ℂ)
    (Q : Law (FaSample V)) : Prop :=
  ∀ i, factorIntegrable p K i F φ ∧ Integrable (faTerm p K F φ i) Q.toMeasure ∧
    factorCov p K i F φ = ∫ ω, faTerm p K F φ i ω ∂Q.toMeasure

def faTransferStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (φ : ℝ → ℝ → ℂ) (Q : Law (FaSample V)) (P : Law (Noise V)),
    faCoupled p K Q P → faSpinData p K F Q → faFieldData p K φ P →
    faTransferred p K F φ Q

def faRealCov (Q : Law (FaSample V)) (K : Profile V) (F : Test n) (W : Noise V → V → ℝ)
    (i : V) : ℝ :=
  ∫ ω, (faValue K F i ω.2 - ∫ η, faValue K F i η.2 ∂Q.toMeasure) * W (faX ω) i ∂Q.toMeasure

def faRegular (P : Law (Noise V)) (W : Noise V → V → ℝ) : Prop :=
  ∀ i, Measurable (fun x => W x i) ∧ Integrable (fun x => W x i) P.toMeasure

def faProject (π : ℂ →L[ℝ] ℝ) (φ : ℝ → ℝ → ℂ) (a b : ℝ) : ℝ := π (φ a b)

def faProjectCovStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (φ : ℝ → ℝ → ℂ) (Q : Law (FaSample V)) (π : ℂ →L[ℝ] ℝ) (i : V),
    faSpinData p K F Q → faTransferred p K F φ Q → faTermEq p K F φ i →
    π (factorCov p K i F φ) = faRealCov Q K F (faField p K (faProject π φ)) i

def faProjectionStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (φ : ℝ → ℝ → ℂ) (Q : Law (FaSample V)) (P : Law (Noise V))
    (π : ℂ →L[ℝ] ℝ) (M : ℝ),
    (∀ z, |π z| ≤ ‖z‖) → faComplexLip M φ → faSpinData p K F Q →
    faFieldData p K φ P → faTransferred p K F φ Q →
    faRealLip M (faProject π φ) ∧ faRegular P (faField p K (faProject π φ)) ∧
      ∀ i, π (factorCov p K i F φ) = faRealCov Q K F (faField p K (faProject π φ)) i

end Parisi
