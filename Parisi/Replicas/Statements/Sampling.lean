module
public import Parisi.Core.Limits

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi

def RepKernelStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X], Measurable (replicas (X := X))

def RepSampleLawStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (n : ℕ) (e : Fin n → ℕ),
    Function.Injective e →
    MeasurePreserving (fun σ => sampleAt σ e) (replicas G).toMeasure
      (Measure.pi (fun _ : Fin n => G.toMeasure))

def repSplice {X : Type} (D : Finset ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i ∈ D then p.2 i else p.1 i

def RepSpliceBoxStatement : Prop :=
  ∀ (X : Type) (D S : Finset ℕ) (B : ℕ → Set X),
    repSplice D ⁻¹' (Set.pi (S : Set ℕ) B) =
      (Set.pi (↑(S.filter fun i => i ∉ D) : Set ℕ) B) ×ˢ
        (Set.pi (↑(S.filter fun i => i ∈ D) : Set ℕ) B)

def RepSpliceMassStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (D S : Finset ℕ) (B : ℕ → Set X),
    (∀ i, MeasurableSet (B i)) →
    ((replicas G).toMeasure.prod (replicas G).toMeasure)
      ((Set.pi (↑(S.filter fun i => i ∉ D) : Set ℕ) B) ×ˢ
        (Set.pi (↑(S.filter fun i => i ∈ D) : Set ℕ) B)) =
      ∏ i ∈ S, G.toMeasure (B i)

def RepSpliceLawStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (D : Finset ℕ),
    MeasurePreserving (repSplice D) ((replicas G).toMeasure.prod (replicas G).toMeasure)
      (replicas G).toMeasure

def RepSeparateStatement : Prop :=
  ∀ (X : Type) (n m : ℕ) (e : Fin n → ℕ) (r : Fin m → ℕ),
    Disjoint (Set.range e) (Set.range r) →
    ∀ p : (ℕ → X) × (ℕ → X),
      sampleAt (repSplice (Finset.univ.image r) p) e = sampleAt p.1 e ∧
      sampleAt (repSplice (Finset.univ.image r) p) r = sampleAt p.2 r

def RepFactorStatement : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (T : Y × Y → Y), MeasurePreserving T (μ.prod μ) μ →
    ∀ f g : Y → ℝ, Integrable f μ → Integrable g μ →
      (∀ p, f (T p) * g (T p) = f p.1 * g p.2) →
      Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) = (∫ x, f x ∂μ) * ∫ x, g x ∂μ

def RepDisjointStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (G : Law X) (n m : ℕ)
    (e : Fin n → ℕ) (r : Fin m → ℕ), Disjoint (Set.range e) (Set.range r) →
    ∀ (F : (Fin n → X) → ℝ) (H : (Fin m → X) → ℝ),
      Integrable (fun σ => F (sampleAt σ e)) (replicas G).toMeasure →
      Integrable (fun σ => H (sampleAt σ r)) (replicas G).toMeasure →
      Integrable (fun σ => F (sampleAt σ e) * H (sampleAt σ r)) (replicas G).toMeasure ∧
      (∫ σ, F (sampleAt σ e) * H (sampleAt σ r) ∂(replicas G).toMeasure) =
        replicaEval G e F * replicaEval G r H

def RepSamplingStatement : Prop :=
  RepKernelStatement ∧ RepSampleLawStatement ∧ RepDisjointStatement

end Parisi
