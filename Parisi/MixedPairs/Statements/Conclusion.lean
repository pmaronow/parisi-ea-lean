module
public import Parisi.Main.Data

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Parisi
open Main Spatial

def MixedPairsQuantitativeStatement : Prop :=
  ∀ p : Parameters, ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x y : Torus d L), Near torusDist (scale d a) x y → ∀ c : Pattern,
      |mixed (finite p d L) x y c - neighborMixed p x x c| ≤
        C / Real.sqrt d.val + Real.sqrt (4 * eta d ^ 2 + (scale d 1)⁻¹)

def MixedPairsCloseStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x y : Torus d L), Near torusDist (scale d a) x y → ∀ c : Pattern,
      |mixed (finite p d L) x y c - neighborMixed p x x c| ≤ ε

def MixedPairsBlockStatement : Prop :=
  ∀ c : Pattern, ∃ f : C(Block 1 4, ℝ),
    ∀ R : Arr, f (block 4 R) = pairTest Subtype.val c R

def MixedPairsMomentStatement : Prop :=
  ∀ (Λ : Law Arr) (c : Pattern), Measurable (pairTest Subtype.val c) ∧
    Integrable (pairTest Subtype.val c) Λ.toMeasure

def MixedPairsOneCenterStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), LocalLaw p Λ → ∀ (c : Pattern) (ε : ℝ), 0 < ε →
    ∀ᶠ d : Dim in atTop, ∀ (L : Side) (x : Torus d L),
      |neighborMixed p x x c - pairMoment Λ c| ≤ ε

def MixedPairsCentersStatement : Prop :=
  ∀ (p : Parameters) (Λ : Law Arr), LocalLaw p Λ →
    (∀ c : Pattern, Measurable (pairTest Subtype.val c) ∧
      Integrable (pairTest Subtype.val c) Λ.toMeasure) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : Dim in atTop, ∀ (L : Side) (x : Torus d L) (c : Pattern),
      |neighborMixed p x x c - pairMoment Λ c| ≤ ε

end Parisi
