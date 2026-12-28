module
public import Parisi.Spatial.Spectrum

@[expose] public section
noncomputable section
open Filter Topology
namespace Parisi
open Spatial

def MixedPairsScaleCancelStatement : Prop :=
  ∀ d : Dim, (∀ u v, scale d u * scale d v = scale d (u + v)) →
    ∀ a : ℝ, scale d a ^ 2 * (scale d (2 * a + 1))⁻¹ = (scale d 1)⁻¹

def MixedPairsEtaStatement : Prop :=
  Tendsto eta atTop (𝓝 0)

def MixedPairsCostLimitStatement : Prop :=
  ∀ (C : ℝ) (u v : Dim → ℝ), Tendsto u atTop (𝓝 0) → Tendsto v atTop atTop →
    Tendsto (fun d => C / Real.sqrt d.val + Real.sqrt (4 * u d ^ 2 + (v d)⁻¹))
      atTop (𝓝 0)

def MixedPairsRangeStatement : Prop :=
  ∀ (p : Parameters) (a : ℝ), 0 < a → ∀ᶠ d : Dim in atTop,
    ∀ (L : Side) (x y : Torus d L), (torusDist x y : ℝ) ≤ scale d a →
    ∀ i j : ℕ, i ≠ j →
      average (finite p d L) (fun σ =>
        ((window (neighbors x) σ i j).val - (window (neighbors y) σ i j).val) ^ 2) ≤
        4 * eta d ^ 2 + (scale d 1)⁻¹

def MixedPairsDecayStatement : Prop :=
  ∀ C : ℝ, Tendsto (fun d : Dim =>
    C / Real.sqrt d.val + Real.sqrt (4 * eta d ^ 2 + (scale d 1)⁻¹)) atTop (𝓝 0)

end Parisi
