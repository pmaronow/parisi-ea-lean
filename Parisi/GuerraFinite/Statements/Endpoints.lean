module
public import Parisi.GuerraFinite.Statements.Sections

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Cascade Contracts

def GFEndpointAStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement → CascadeMarkingStatement → PoissonWeightsStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (r : ℕ) (p : Parameters)
    (ν : OrderLaw) (q : Fin (r+1) → UnitQ) (h : V → ℝ),
    AtomicGrid ν q → ValidLevels (levels ν q) →
    GFControl ((gfOuter V).prod (gfNoise V r)) (gfHA p q) →
    gfTotal h (levels ν q) ((gfOuter V).prod (gfNoise V r)) (gfHA p q) =
      Fintype.card V * fixedPressure p h + Fintype.card V * gfPenalty p ν q - gfBase h

def GFEndpointBStatement : Prop :=
  GaussianStatement → ScalarSmoothingStatement → CascadeMarkingStatement → PoissonWeightsStatement →
  FiniteRecursionStatement →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (p : Parameters)
    (ν : OrderLaw) (q : Fin (r+1) → UnitQ) (h : V → ℝ),
    AtomicGrid ν q → ValidLevels (levels ν q) →
    GFControl ((iid V).toMeasure.prod (gfNoise V r)) (gfHB p q) →
    gfTotal h (levels ν q) ((iid V).toMeasure.prod (gfNoise V r)) (gfHB p q) =
      (∑ i, phi p ν (h i)) - Fintype.card V * gfExtra p q - gfBase h

def GFFinishStatement : Prop :=
  ∀ (N t q m a b L : ℝ), 0 < N →
    N * a + N * (t/4 * (q^2 - m)) - L ≤
      b - N * (t * (1-q)/2) - L + N * t / 2 * (1-q)^2 / 2 →
    a ≤ b / N - t/4 * (1-m)

def GFProcessBoundsStatement : Prop :=
  GaussianStatement →
  ∀ (X Ω : Type) [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → X → ℝ)
    (C : X → X → ℝ) (d : ℝ), GFImage μ H C → (∀ x, C x x = d) →
      GFControl μ H ∧ GFCutLimit μ H

def GFAtGridStatement : Prop :=
  WeightedInterpolationStatement → NormalRealizationStatement → FiniteRecursionStatement →
  CascadeMarkingStatement → PoissonWeightsStatement → GaussianStatement → ScalarSmoothingStatement →
  ∀ (p : Parameters) (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (h : V → ℝ) (ν : OrderLaw) (r : ℕ) (q : Fin (r+1) → UnitQ),
    AtomicGrid ν q → ValidLevels (levels ν q) →
    fixedPressure p h ≤ mean (fun i => phi p ν (h i)) - p.t/4 * (1 - moment ν 2)

end Parisi
