module
public import Parisi.Local.Profile
public import Parisi.Core.Interface

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
namespace Parisi
open Local Contracts

namespace Typical

abbrev Cloud (C : Radius) := Law (Overlaps C.val) × Law (Overlaps C.val)

def vertex (p : Parameters) (C : Radius) (D : System) (i : D.V) : Cloud C :=
  (fullLaw p C D.K i, minusLaw p C D.K i)

def limit (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)) : Prop :=
  ∀ f : C(Cloud C, ℝ),
    Tendsto (fun n => mean (fun i => f (vertex p C (D n) i))) atTop
      (𝓝 (∫ x, f x ∂Θ.toMeasure))

def vanishes (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)) : Prop :=
  ∀ d : Cloud C → ℝ, Continuous d → (∀ x, 0 ≤ d x) →
    Tendsto (fun n => mean (fun i => d (vertex p C (D n) i))) atTop (𝓝 0) →
    ∀ x ∈ Θ.toMeasure.support, d x = 0

end Typical

open Typical

def TypicalTopologyStatement : Prop :=
  WeakLawsStatement → ∀ C : Radius, BorelSpace (Cloud C) ∧ CompactSpace (Cloud C) ∧
    MetrizableSpace (Cloud C) ∧ SecondCountableTopology (Cloud C)

def TypicalFiniteLawStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] (V : Type) [Fintype V] [Nonempty V]
    (z : V → X), ∃ μ : Law X, ∀ f : C(X, ℝ),
      mean (fun i => f (z i)) = ∫ x, f x ∂μ.toMeasure

def TypicalWeakSubseqStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] (P : ℕ → Law X),
    ∃ (k : ℕ → ℕ) (Θ : Law X), StrictMono k ∧ ∀ f : C(X, ℝ),
      Tendsto (fun n => ∫ x, f x ∂(P (k n)).toMeasure) atTop (𝓝 (∫ x, f x ∂Θ.toMeasure))

def TypicalZeroStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [MetrizableSpace X] (μ : Law X) (d : X → ℝ), Continuous d → (∀ x, 0 ≤ d x) →
      (∫ x, d x ∂μ.toMeasure) = 0 → ∀ x ∈ μ.toMeasure.support, d x = 0

def TypicalExtractStatement : Prop :=
  WeakLawsStatement → ∀ (p : Parameters) (C : Radius) (D : ℕ → System),
    ∃ (k : ℕ → ℕ) (Θ : Law (Cloud C)), StrictMono k ∧ limit p C (D ∘ k) Θ

def TypicalSupportStatement : Prop :=
  WeakLawsStatement → ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    limit p C D Θ → vanishes p C D Θ

def TypicalClosedTransferStatement : Prop :=
  ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    MetrizableSpace (Cloud C) → vanishes p C D Θ →
    ∀ s : Set (Cloud C), IsClosed s → (∀ n i, vertex p C (D n) i ∈ s) →
      Θ.toMeasure.support ⊆ s

def TypicalClosedStatement : Prop :=
  WeakLawsStatement → ∀ (p : Parameters) (C : Radius) (D : ℕ → System) (Θ : Law (Cloud C)),
    limit p C D Θ → ∀ s : Set (Cloud C), IsClosed s → (∀ n i, vertex p C (D n) i ∈ s) →
      Θ.toMeasure.support ⊆ s

end Parisi
