module
public import Parisi.Core.Limits
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
namespace Parisi

def wlTest {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (P : Dim → Law X) (Q : Law X) (f : C(X, ℝ)) : Prop :=
  Tendsto (fun d => ∫ x, f x ∂(P d).toMeasure) atTop (𝓝 (∫ x, f x ∂Q.toMeasure))

def wlFamily {X : Type} [TopologicalSpace X] (S : Set C(X, ℝ)) : Prop :=
  1 ∈ S ∧ (∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) ∧
    ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y

def wlApproxStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (S : Set C(X, ℝ)),
    wlFamily S → ∀ f : C(X, ℝ), ∀ ε : ℝ, 0 < ε →
      ∃ g ∈ Submodule.span ℝ S, ‖g - f‖ < ε

def wlSpanStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] (P : Dim → Law X) (Q : Law X) (S : Set C(X, ℝ)),
    (∀ f ∈ S, wlTest P Q f) → ∀ g ∈ Submodule.span ℝ S, wlTest P Q g

def wlIntegralDistStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] (μ : Law X) (g f : C(X, ℝ)),
    dist (∫ x, g x ∂μ.toMeasure) (∫ x, f x ∂μ.toMeasure) ≤ ‖g - f‖

def wlTransferStatement : Prop :=
  ∀ (a : Dim → ℝ) (b : ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ (u : Dim → ℝ) (v : ℝ), Tendsto u atTop (𝓝 v) ∧
      (∀ d, dist (u d) (a d) ≤ ε) ∧ dist v b ≤ ε) →
    Tendsto a atTop (𝓝 b)

def wlDenseTestsStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] (P : Dim → Law X) (Q : Law X) (S : Set C(X, ℝ)),
    (∀ f : C(X, ℝ), ∀ ε : ℝ, 0 < ε → ∃ g ∈ S, ‖g - f‖ < ε) →
    (∀ g ∈ S, wlTest P Q g) → WeakTests P Q

def wlDensityStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] (P : Dim → Law X) (Q : Law X) (S : Set C(X, ℝ)),
    wlFamily S → (WeakTests P Q ↔ ∀ f ∈ S, wlTest P Q f)

end Parisi
