module
public import Parisi.GuerraFinite.Statements.Images
public import Parisi.Local.Interface

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace Parisi
open Cascade Contracts Local

variable {X Ω : Type} [MeasurableSpace Ω]

def gfExp [MeasurableSpace X] (ν : Measure X) (H : Ω → X → ℝ) (ω : Ω) : ℝ :=
  ∫ x, Real.exp (H ω x) ∂ν

def gfExpected [MeasurableSpace X] (μ : Measure Ω) (ν : Measure X) (H : Ω → X → ℝ) : ℝ :=
  ∫ ω, Real.log (gfExp ν H ω) ∂μ

def gfCutLaw [MeasurableSpace X] (ν : Measure X) (s : Finset X) : Measure X :=
  (ν ↑s)⁻¹ • ν.restrict ↑s

def gfCutMass [MeasurableSpace X] (ν : Measure X) (s : Finset X) (i : s) : ℝ :=
  ν.real {i.val} / ν.real ↑s

def gfMatrix {I : Type} (C : X → X → ℝ) (x : I → X) : Matrix I I ℝ :=
  Matrix.of fun i j => C (x i) (x j)

def gfListLog {I : Type} [Fintype I] (μ : Measure Ω) (H : Ω → X → ℝ)
    (x : I → X) (w : I → ℝ) : ℝ :=
  ∫ ω, Real.log (∑ i, w i * Real.exp (H ω (x i))) ∂μ

def GFHasMarginals [MeasurableSpace X] (μ : Measure Ω) (H : Ω → X → ℝ) (d : ℝ) : Prop :=
  Measurable (Function.uncurry H) ∧
    ∀ x, μ.map (fun ω => H ω x) = gaussianReal 0 d.toNNReal

def GFCutLimit [MeasurableSpace X] (μ : Measure Ω) (H : Ω → X → ℝ) : Prop :=
  ∀ (ν : Measure X) [IsProbabilityMeasure ν] (s : ℕ → Finset X),
    (∀ n, ν ↑(s n) ≠ 0) → (∀ x, ∀ᶠ n in atTop, x ∈ s n) →
    Tendsto (fun n => gfExpected μ (gfCutLaw ν (s n)) H) atTop (𝓝 (gfExpected μ ν H))

def GFMarginalStatement : Prop :=
  GaussianStatement → ∀ (X Ω : Type) [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → X → ℝ)
    (C : X → X → ℝ) (d : ℝ), GFImage μ H C → (∀ x, C x x = d) → GFHasMarginals μ H d

def GFListLawStatement : Prop :=
  NormalRealizationStatement → ∀ (X Ω I : Type) [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    (μ : Measure Ω) (H : Ω → X → ℝ) (C : X → X → ℝ), GFImage μ H C →
    ∀ x : I → X, (gfMatrix C x).PosSemidef ∧
      ∀ w : I → ℝ, gfListLog μ H x w = weightedLog w (gfMatrix C x)

def GFExhaustStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    (ν : Measure X) [IsProbabilityMeasure ν],
    ∃ s : ℕ → Finset X, (∀ n, ν ↑(s n) ≠ 0) ∧ ∀ x, ∀ᶠ n in atTop, x ∈ s n

def GFCutIntegralStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset X), ν ↑s ≠ 0 →
    IsProbabilityMeasure (gfCutLaw ν s) ∧
    (∀ i : s, 0 ≤ gfCutMass ν s i) ∧ (∑ i : s, gfCutMass ν s i) = 1 ∧
    ∀ f : X → ℝ, (∫ x, f x ∂gfCutLaw ν s) = ∑ i : s, gfCutMass ν s i * f i.val

def GFCutValueStatement : Prop :=
  NormalRealizationStatement →
  ∀ (X Ω : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [DecidableEq X]
    [MeasurableSpace Ω] (μ : Measure Ω) (H : Ω → X → ℝ) (C : X → X → ℝ),
    GFImage μ H C → ∀ (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset X), ν ↑s ≠ 0 →
    (gfMatrix C (fun i : s => i.val)).PosSemidef ∧
    gfExpected μ (gfCutLaw ν s) H =
      weightedLog (gfCutMass ν s) (gfMatrix C (fun i : s => i.val))

def GFCutComparisonStatement : Prop :=
  WeightedInterpolationStatement → NormalRealizationStatement →
  ∀ (X Ω T : Type) [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
    [MeasurableSpace Ω] [MeasurableSpace T] (μ : Measure Ω) (ρ : Measure T)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (A : Ω → X → ℝ) (B : T → X → ℝ) (C E : X → X → ℝ) (D : ℝ),
    GFImage μ A C → GFImage ρ B E → GFCutLimit μ A → GFCutLimit ρ B →
    (∀ x y, E x y ≤ C x y) → (∀ x, C x x - E x x ≤ D) →
    ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      gfExpected μ ν A ≤ gfExpected ρ ν B + D/2

end Parisi
