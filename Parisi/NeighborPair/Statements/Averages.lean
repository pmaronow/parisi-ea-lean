module
public import Parisi.NeighborPair.Statements.Transport

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main

def npRegular {V : Type} (P : Ensemble V) (F : (ℕ → Spin V) → ℝ) : Prop :=
  Measurable F ∧
  (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) ∧
  Measurable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure) ∧
  Integrable (fun G => ∫ σ, F σ ∂(replicas G).toMeasure) P.toMeasure

def npPairMeasurableStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L) (c : Pattern), Measurable (npPairTest x z c)

def npProbabilityBoundStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : Law X) (f : X → ℝ),
    Measurable f → (∀ x, |f x| ≤ 1) →
    Integrable f P.toMeasure ∧ |∫ x, f x ∂P.toMeasure| ≤ 1

def npKernelMeasurableStatement : Prop :=
  ∀ (V : Type) (F : (ℕ → Spin V) → ℝ),
    Measurable (replicas (X := Spin V)) → Measurable F →
    (∀ G : Law (Spin V), Integrable F (replicas G).toMeasure) →
    Measurable (fun G : Law (Spin V) => ∫ σ, F σ ∂(replicas G).toMeasure)

def npNestedStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (F : (ℕ → Spin V) → ℝ),
    Measurable (replicas (X := Spin V)) → Measurable F → (∀ σ, |F σ| ≤ 1) →
    npRegular P F ∧ |average P F| ≤ 1

def npMixedBoundStatement : Prop :=
  ∀ (d : Dim) (L : Side) (P : Ensemble (Torus d L)) (x z : Torus d L) (c : Pattern),
    npRegular P (npPairTest x z c) ∧ |mixed P x z c| ≤ 1

def npMeanInterchangeStatement : Prop :=
  ∀ (V I : Type) (P : Ensemble V) (S : Finset I) (F : I → (ℕ → Spin V) → ℝ),
    S.Nonempty → (∀ i ∈ S, npRegular P (F i)) →
    let H := fun σ => (∑ i ∈ S, F i σ) / S.card
    npRegular P H ∧ average P H = (∑ i ∈ S, average P (F i)) / S.card

def npWindowProductStatement : Prop :=
  ∀ (d : Dim) (L : Side) (x z : Torus d L) (c : Pattern) (σ : Spatial.Config d L),
    let S := (neighbors x).val ×ˢ (neighbors z).val
    (window (neighbors x) σ 0 1).val *
      (window (neighbors z) σ c.labels.1 c.labels.2).val =
      (∑ w ∈ S, npPairTest w.1 w.2 c σ) / S.card

def npWindowAverageStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x z : Torus d L) (c : Pattern),
    let S := (neighbors x).val ×ˢ (neighbors z).val
    npRegular (finite p d L) (fun σ => (window (neighbors x) σ 0 1).val *
      (window (neighbors z) σ c.labels.1 c.labels.2).val) ∧
    neighborMixed p x z c = (∑ w ∈ S, mixed (finite p d L) w.1 w.2 c) / S.card

end Parisi
