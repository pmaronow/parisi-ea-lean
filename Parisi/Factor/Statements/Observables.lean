module
public import Parisi.Factor.Statements.Comparison
public import Parisi.Factor.Statements.Law

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Local Contracts

variable {V : Type} {n : ℕ}

def faU (n : ℕ) (σ : ℕ → Spin V) : FaSigns n V :=
  fun r => decide (σ r.1.val.1.val r.2 = σ r.1.val.2.val r.2)

def faBounded {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ B : ℝ, ∀ x, |f x| ≤ B

def faValue [Fintype V] (K : Profile V) (F : Test n) (i : V) (σ : ℕ → Spin V) : ℝ :=
  readOff F (weighted (K i) σ)

def faEvaluateStatement : Prop :=
  ∀ (V : Type) [Fintype V] (n : ℕ) (K : Profile V) (F : Test n) (i : V)
      (σ : ℕ → Spin V), F (faBlock K (faU n σ) i) = faValue K F i σ

def faUMeasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ), Measurable (faU (V := V) n)

def faFiniteValueStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) (K : Profile V) (F : Test n) (i : V),
    Measurable (faU (V := V) n) →
    (∀ σ, F (faBlock K (faU n σ) i) = faValue K F i σ) →
    faBounded (faValue K F i)

def faReplicaMeanMeasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (f : (ℕ → Spin V) → ℝ),
    Measurable (replicas (X := Spin V)) → faBounded f →
    faBounded (fun G : Law (Spin V) => ∫ σ, f σ ∂(replicas G).toMeasure)

def faAverageStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (Q : Law (FaSample V)) (f : (ℕ → Spin V) → ℝ), faJoint p K Q → faBounded f →
    faBounded (fun G : Law (Spin V) => ∫ σ, f σ ∂(replicas G).toMeasure) →
    Integrable (fun ω => f ω.2) Q.toMeasure ∧
    (∫ ω, f ω.2 ∂Q.toMeasure) = average (profileEnsemble p K) f

def faSpinData [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (F : Test n) (Q : Law (FaSample V)) : Prop :=
  ∀ i, faBounded (faValue K F i) ∧ Integrable (fun ω => faValue K F i ω.2) Q.toMeasure ∧
    (∫ ω, faValue K F i ω.2 ∂Q.toMeasure) = fullMean p K i F

def faSpinDataStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (n : ℕ)
    (F : Test n) (Q : Law (FaSample V)), faJoint p K Q → faSpinData p K F Q

def faL1LipStatement : Prop :=
  ∀ (M : ℝ) (φ : ℝ → ℝ → ℂ), 0 ≤ M → faComplexLip M φ →
    ∀ a b c d, ‖φ a b - φ c d‖ ≤ M * (|a-c| + |b-d|)

def faFieldMeasStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V) (i : V)
    (M : ℝ) (φ : ℝ → ℝ → ℂ), 0 ≤ M →
    (∀ a b c d, ‖φ a b - φ c d‖ ≤ M * (|a-c| + |b-d|)) →
    Measurable (fun x => faField p K φ x i)

def faLocalBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (i : V) (z : Noise V) (σ : Spin V),
    |Real.sqrt p.γ * gaugeNoise σ z (Sum.inl i)| + |faY p K (gaugeNoise σ z) i| ≤
      (Real.sqrt p.γ + ∑ j, Real.sqrt (p.t * K i j)) * envelope 1 z

def faGrowthStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (i : V) (M : ℝ) (φ : ℝ → ℝ → ℂ), 0 ≤ M → faComplexLip M φ →
    ∃ D : ℝ, ∀ (z : Noise V) (σ : Spin V),
      ‖faField p K φ (gaugeNoise σ z) i‖ ≤ ‖φ 0 0‖ + D * envelope 1 z

def faMarginalL1Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Q : Law (FaSample V)) (P : Law (Noise V))
    (f : Noise V → ℂ) (B D : ℝ),
    MeasurePreserving Prod.fst Q.toMeasure (iid (Features V)).toMeasure →
    MeasurePreserving faX Q.toMeasure P.toMeasure → Measurable f →
    Integrable (envelope 1) (iid (Features V)).toMeasure →
    (∀ (z : Noise V) (σ : Spin V), ‖f (gaugeNoise σ z)‖ ≤ B + D * envelope 1 z) →
    Integrable f P.toMeasure

def faFieldData [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (φ : ℝ → ℝ → ℂ) (P : Law (Noise V)) : Prop :=
  ∀ i, Measurable (fun x => faField p K φ x i) ∧
    Integrable (fun x => faField p K φ x i) P.toMeasure ∧
    ∀ z : Noise V, ∃ B : ℝ, ∀ σ : Spin V, ‖faField p K φ (gaugeNoise σ z) i‖ ≤ B

def faFieldDataStatement : Prop :=
  GaussianStatement → ∀ (V : Type) [Fintype V] [DecidableEq V] (p : Parameters) (K : Profile V)
    (M : ℝ) (φ : ℝ → ℝ → ℂ) (Q : Law (FaSample V)) (P : Law (Noise V)),
    faCoupled p K Q P → 0 ≤ M → faComplexLip M φ → faFieldData p K φ P

end Parisi
