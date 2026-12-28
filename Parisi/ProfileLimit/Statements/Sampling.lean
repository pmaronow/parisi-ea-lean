module
public import Parisi.Core.Limits

@[expose] public section
open MeasureTheory
namespace Parisi

def plimLiftMeasurableStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (S : X → X), Measurable S →
    Measurable (fun G : Law X => G.map S) ∧
    Measurable (fun σ : ℕ → X => fun i => S (σ i))

def plimReplicaMapStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (S : X → X), Measurable S →
    ∀ G : Law X, (replicas G).toMeasure.map (fun σ i => S (σ i)) =
      (replicas (G.map S)).toMeasure

def plimSampleIntegrableStatement : Prop :=
  ∀ (V : Type) [Fintype V], BorelSpace (Law (Spin V)) →
    ∀ (F : (ℕ → Spin V) → ℝ), Continuous F →
      Continuous (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) →
      (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
      ∀ P : Ensemble V,
        Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure

def plimChangeAverageStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (S : Spin V → Spin V) (F : (ℕ → Spin V) → ℝ),
    Measurable S →
    Measurable (fun G : Law (Spin V) => G.map S) →
    Measurable (fun σ : ℕ → Spin V => fun i => S (σ i)) →
    (∀ G : Law (Spin V), (replicas G).toMeasure.map (fun σ i => S (σ i)) =
      (replicas (G.map S)).toMeasure) →
    P.map (fun G => G.map S) = P →
    (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) →
    Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure →
    average P F = average P (fun σ => F (fun i => S (σ i)))

def plimSampleStatement : Prop :=
  ∀ (V : Type) [Fintype V] (P : Ensemble V) (S : Spin V → Spin V),
    Measurable S → P.map (fun G => G.map S) = P →
    ∀ (A : Window V) (f : C(Arr, ℝ)),
      average P (fun σ => f (window A σ)) =
      average P (fun σ => f (window A (fun i => S (σ i))))

end Parisi
