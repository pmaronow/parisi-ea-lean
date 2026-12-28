module
public import Parisi.MixedPairs.Statements.Expectation
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory
namespace Parisi
open Main

def MixedPairsEntryStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (R : X → Arr), Continuous R → ∀ i j : ℕ, mixedPairsBounded 1 (fun x => (R x i j).val)

def MixedPairsProductsStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (f g : X → ℝ),
    mixedPairsBounded 1 f → mixedPairsBounded 1 g →
    mixedPairsBounded 1 (fun x => f x * g x) ∧
    mixedPairsBounded 4 (fun x => (f x - g x) ^ 2)

def MixedPairsContractionStatement : Prop :=
  ∀ (V : Type) (P : Ensemble V) (u v w : (ℕ → Spin V) → ℝ),
    mixedPairsBounded 1 u → mixedPairsBounded 1 v → mixedPairsBounded 1 w →
    |average P (fun σ => u σ * v σ) - average P (fun σ => u σ * w σ)| ≤
      Real.sqrt (average P (fun σ => (w σ - v σ) ^ 2))

def MixedPairsReplacementStatement : Prop :=
  ∀ (p : Parameters) (d : Dim) (L : Side) (x y : Torus d L) (c : Pattern),
    |neighborMixed p x y c - neighborMixed p x x c| ≤
      Real.sqrt (average (finite p d L) (fun σ =>
        ((window (neighbors x) σ c.labels.1 c.labels.2).val -
         (window (neighbors y) σ c.labels.1 c.labels.2).val) ^ 2))

end Parisi
